import * as vscode from 'vscode';
import * as path from 'node:path';
import { promises as fs } from 'node:fs';
import { parseIlean, type IleanFile, type Position, type Range } from './ileanParser.js';
import {
  buildGraph,
  type FocusFileIlean,
  type GraphData,
  type NodeKind,
} from './graphModel.js';
import {
  splitLines,
  kindAtRange,
  findStatementEnd,
  extractSignature,
  sliceDeclaration,
} from './source.js';
import { GraphPanel } from './webview/panel.js';

interface ResolvedFocusFile {
  leanFile: string;   // absolute path
  ileanFile: string;  // absolute path
}

// .lean files whose .ilean is older than the source. Byte-for-byte the ranges
// may still be usable, but they can silently point at the wrong text, so we
// suppress source slicing and warn instead.
let staleFilesGlobal: Set<string> = new Set();

export function activate(context: vscode.ExtensionContext) {
  const state: {
    panel: GraphPanel | null;
    watcher: vscode.FileSystemWatcher | null;
    editorListener: vscode.Disposable | null;
  } = { panel: null, watcher: null, editorListener: null };

  const showCmd = vscode.commands.registerCommand('leanGraph.show', async () => {
    if (state.panel) {
      state.panel.reveal();
    } else {
      state.panel = await GraphPanel.create(context, {
        onDispose: () => {
          state.panel = null;
          state.watcher?.dispose();
          state.watcher = null;
          state.editorListener?.dispose();
          state.editorListener = null;
        },
        onOpenInEditor: (leanFile, line) => openInEditor(leanFile, line),
        loadSnapshots: () =>
          context.workspaceState.get<Record<string, unknown>>('leanGraph.snapshots', {}),
        saveSnapshots: (s) =>
          Promise.resolve(context.workspaceState.update('leanGraph.snapshots', s)),
      });
    }
    await refresh(context, state.panel!);
    setupWatcher(context, state);
    setupEditorListener(context, state);
  });

  const refreshCmd = vscode.commands.registerCommand('leanGraph.refresh', async () => {
    if (!state.panel) {
      vscode.window.showInformationMessage(
        'Lean Graph: open the graph first via "Lean Graph: Show Dependency Graph".',
      );
      return;
    }
    await refresh(context, state.panel);
  });

  const cfgListener = vscode.workspace.onDidChangeConfiguration((e) => {
    if (e.affectsConfiguration('leanGraph')) {
      setupWatcher(context, state);
      setupEditorListener(context, state);
      if (state.panel) refresh(context, state.panel);
    }
  });

  context.subscriptions.push(showCmd, refreshCmd, cfgListener);
}

export function deactivate() {}

async function refresh(_context: vscode.ExtensionContext, panel: GraphPanel) {
  const focusFiles = await resolveFocusFiles();
  if (focusFiles.length === 0) {
    panel.postGraph({ nodes: [], edges: [] }, {
      message:
        'No Lean file to graph. Open a .lean file in the editor, or set "leanGraph.focusFiles" to a list of workspace-relative paths.',
    });
    return;
  }

  const focusIleans = await Promise.all(
    focusFiles.map(async (f): Promise<FocusFileIlean> => {
      let ilean: IleanFile | null = null;
      try {
        ilean = parseIlean(await fs.readFile(f.ileanFile, 'utf8'));
      } catch {
        ilean = null;
      }
      return { leanFile: f.leanFile, ileanFile: f.ileanFile, ilean };
    }),
  );

  const missing = focusIleans.filter((f) => f.ilean === null);
  const cfg = vscode.workspace.getConfiguration('leanGraph');
  const includeConstructors = cfg.get<boolean>('showConstructors', false);
  const showExternalDeps = cfg.get<boolean>('showExternalDeps', false);

  // Read the .lean sources: needed for node kinds, signatures, and the
  // statement/proof boundary.
  const fileLines = new Map<string, string[]>();
  const staleFiles = new Set<string>();
  const staleNames: string[] = [];
  for (const f of focusIleans) {
    if (!f.ilean) continue;
    try {
      fileLines.set(f.leanFile, splitLines(await fs.readFile(f.leanFile, 'utf8')));
    } catch {
      continue;
    }
    // Unlike Coq's .glob, .ilean carries no source digest, so staleness is
    // detected by mtime instead.
    try {
      const [srcStat, ileanStat] = await Promise.all([
        fs.stat(f.leanFile),
        fs.stat(f.ileanFile),
      ]);
      if (srcStat.mtimeMs > ileanStat.mtimeMs) {
        staleFiles.add(f.leanFile);
        staleNames.push(path.basename(f.leanFile));
      }
    } catch {
      // If either stat fails, assume fresh rather than blocking the graph.
    }
  }
  staleFilesGlobal = staleFiles;

  // Derive per-declaration kind and statement-end. Constructors, structure
  // fields and anonymous examples appear only under `references`, so both
  // sources have to be walked.
  const kinds = new Map<string, NodeKind>();
  const statementEnds = new Map<string, Position>();
  const register = (name: string, range: Range, lines: string[]) => {
    if (kinds.has(name)) return;
    kinds.set(name, kindAtRange(lines, range, name));
    const end = findStatementEnd(lines, range);
    if (end) statementEnds.set(name, end);
  };
  for (const f of focusIleans) {
    if (!f.ilean) continue;
    const lines = fileLines.get(f.leanFile);
    if (!lines) continue;
    for (const d of f.ilean.decls) register(d.name, d.range, lines);
    for (const r of f.ilean.references) {
      if (r.module === f.ilean.module && r.definition) {
        register(r.name, r.definition.range, lines);
      }
    }
  }

  const data: GraphData = buildGraph(focusIleans, {
    includeConstructors,
    showExternalDeps,
    kinds,
    statementEnds,
  });

  const enrichedNodes = data.nodes.map((n) => {
    const lines = fileLines.get(n.leanFile);
    let signature = n.external ? n.id : `${n.kind} ${n.ident}`;
    if (lines && !n.external && !staleFiles.has(n.leanFile)) {
      try {
        signature = extractSignature(lines, n.range);
      } catch {
        // keep the fallback
      }
    }
    return {
      ...n,
      signature,
      file: n.external ? n.module : path.basename(n.leanFile),
      // The webview expects 1-based lines for "open in editor".
      line: n.selectionRange.start.line + 1,
    };
  });

  const warningParts: string[] = [];
  if (missing.length > 0) {
    warningParts.push(
      `Could not read ${missing.length} .ilean file(s). Run \`lake build\` to generate them.`,
    );
  }
  if (staleNames.length > 0) {
    warningParts.push(
      `${staleNames.length} file(s) changed since the last build (${staleNames.join(
        ', ',
      )}). Run \`lake build\` to refresh.`,
    );
  }

  const filesMeta = focusIleans.map((f) => ({
    file: path.basename(f.leanFile),
    vFile: f.leanFile,
    module: f.ilean?.module ?? '',
    nodeCount: enrichedNodes.filter((n) => n.leanFile === f.leanFile).length,
    available: f.ilean !== null,
  }));

  panel.postGraph(
    { nodes: enrichedNodes, edges: data.edges },
    { message: warningParts.join(' ') || undefined, files: filesMeta },
  );
}

/**
 * Focus files come either from an explicit setting or, by default, from the
 * active editor.
 */
async function resolveFocusFiles(): Promise<ResolvedFocusFile[]> {
  const cfg = vscode.workspace.getConfiguration('leanGraph');
  const configured = cfg.get<string[]>('focusFiles', []);
  const folders = vscode.workspace.workspaceFolders ?? [];
  if (folders.length === 0) return [];
  const root = folders[0].uri.fsPath;

  let leanFiles: string[];
  if (configured.length > 0) {
    leanFiles = configured.map((rel) => (path.isAbsolute(rel) ? rel : path.join(root, rel)));
  } else {
    const active = vscode.window.activeTextEditor?.document;
    if (!active || !isLeanDocument(active)) return [];
    leanFiles = [active.uri.fsPath];
  }

  const result: ResolvedFocusFile[] = [];
  for (const leanFile of leanFiles) {
    const ileanFile = await resolveIleanPath(leanFile, root);
    if (ileanFile) result.push({ leanFile, ileanFile });
  }
  return result;
}

/**
 * Map a .lean source path to its built .ilean.
 *
 * Lake mirrors the source tree under `.lake/build/lib/lean`, so
 * `<pkg>/Playground/Basic.lean` → `<pkg>/.lake/build/lib/lean/Playground/Basic.ilean`.
 * Older toolchains used `build/lib`, so both are probed. The layout can also be
 * overridden outright via `leanGraph.ileanFileLocation`.
 */
async function resolveIleanPath(leanFile: string, root: string): Promise<string | null> {
  const cfg = vscode.workspace.getConfiguration('leanGraph');
  const template = cfg.get<string>('ileanFileLocation', 'auto');
  const name = path.basename(leanFile, '.lean');
  const dir = path.dirname(path.relative(root, leanFile));

  if (template !== 'auto') {
    return template
      .replaceAll('${workspaceFolder}', root)
      .replaceAll('${dir}', dir)
      .replaceAll('${name}', name);
  }

  const rel = path.relative(root, leanFile).replace(/\.lean$/, '.ilean');
  const candidates = [
    path.join(root, '.lake', 'build', 'lib', 'lean', rel),
    path.join(root, '.lake', 'build', 'lib', rel),
    path.join(root, 'build', 'lib', rel),
  ];
  for (const c of candidates) {
    try {
      await fs.access(c);
      return c;
    } catch {
      continue;
    }
  }
  return candidates[0]; // report the expected path in the "missing" warning
}

function setupWatcher(
  context: vscode.ExtensionContext,
  state: { panel: GraphPanel | null; watcher: vscode.FileSystemWatcher | null },
) {
  state.watcher?.dispose();
  state.watcher = null;
  if (!state.panel) return;
  const folders = vscode.workspace.workspaceFolders ?? [];
  if (folders.length === 0) return;

  // Watch every built .ilean so the graph refreshes after `lake build`.
  const rel = new vscode.RelativePattern(folders[0], '**/*.ilean');
  const w = vscode.workspace.createFileSystemWatcher(rel);
  const handler = () => state.panel && refresh(context, state.panel);
  w.onDidChange(handler);
  w.onDidCreate(handler);
  w.onDidDelete(handler);
  state.watcher = w;
}

/** In active-editor mode, re-graph whenever the focused Lean file changes. */
function setupEditorListener(
  context: vscode.ExtensionContext,
  state: { panel: GraphPanel | null; editorListener: vscode.Disposable | null },
) {
  state.editorListener?.dispose();
  state.editorListener = null;
  if (!state.panel) return;

  const configured = vscode.workspace
    .getConfiguration('leanGraph')
    .get<string[]>('focusFiles', []);
  if (configured.length > 0) return; // explicit focus files win

  state.editorListener = vscode.window.onDidChangeActiveTextEditor((editor) => {
    if (editor && isLeanDocument(editor.document) && state.panel) {
      refresh(context, state.panel);
    }
  });
}

/**
 * Identify a Lean source file. The `lean4` language id is only set when the
 * official Lean extension is installed and active, which isn't guaranteed —
 * notably not under `--disable-extensions` — so fall back to the file suffix.
 */
function isLeanDocument(doc: vscode.TextDocument): boolean {
  return doc.languageId === 'lean4' || doc.uri.fsPath.endsWith('.lean');
}

async function openInEditor(leanFile: string, line: number) {
  try {
    const doc = await vscode.workspace.openTextDocument(vscode.Uri.file(leanFile));
    const editor = await vscode.window.showTextDocument(doc, { preview: false });
    const pos = new vscode.Position(Math.max(0, line - 1), 0);
    editor.selection = new vscode.Selection(pos, pos);
    editor.revealRange(new vscode.Range(pos, pos), vscode.TextEditorRevealType.InCenter);
  } catch (err) {
    vscode.window.showErrorMessage(`Lean Graph: failed to open ${leanFile}: ${err}`);
  }
}

/**
 * Return a node's source text for the webview's hover preview. For theorems
 * the text is clipped at the end of the statement, so proof bodies never leave
 * the extension process.
 */
export async function getNodeSource(
  leanFile: string,
  startLine: number,
  startColumn: number,
  endLine: number,
  endColumn: number,
  kind?: string,
): Promise<{ text: string; startLine: number }> {
  if (staleFilesGlobal.has(leanFile)) {
    return {
      text: '-- Source unavailable: this file changed since the last `lake build`.',
      startLine: startLine + 1,
    };
  }
  const lines = splitLines(await fs.readFile(leanFile, 'utf8'));
  const range: Range = {
    start: { line: startLine, column: startColumn },
    end: { line: endLine, column: endColumn },
  };
  return sliceDeclaration(lines, range, { clipToStatement: kind === 'lemma' });
}
