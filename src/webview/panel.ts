import * as vscode from 'vscode';
import * as path from 'node:path';
import { promises as fs } from 'node:fs';
import { getNodeSource } from '../extension.js';
import type { GraphData } from '../graphModel.js';

export interface GraphPanelOptions {
  onDispose: () => void;
  onOpenInEditor: (vFile: string, line: number) => void;
  loadSnapshots: () => Record<string, unknown>;
  saveSnapshots: (snapshots: Record<string, unknown>) => Promise<void>;
}

interface WebviewMessage {
  type: string;
  [k: string]: unknown;
}

export class GraphPanel {
  private constructor(
    private readonly panel: vscode.WebviewPanel,
    private readonly extensionUri: vscode.Uri,
    private readonly opts: GraphPanelOptions,
  ) {
    panel.onDidDispose(() => this.opts.onDispose());
    panel.webview.onDidReceiveMessage((m: WebviewMessage) => this.onMessage(m));
  }

  static async create(
    context: vscode.ExtensionContext,
    opts: GraphPanelOptions,
  ): Promise<GraphPanel> {
    const panel = vscode.window.createWebviewPanel(
      'leanGraph',
      'Lean Dependency Graph',
      vscode.ViewColumn.Active,
      {
        enableScripts: true,
        retainContextWhenHidden: true,
        localResourceRoots: [vscode.Uri.joinPath(context.extensionUri, 'media')],
      },
    );
    const gp = new GraphPanel(panel, context.extensionUri, opts);
    panel.webview.html = await gp.buildHtml();
    return gp;
  }

  reveal() {
    this.panel.reveal();
  }

  postGraph(
    data: GraphData,
    extras: {
      layout?: string;
      message?: string;
      files?: Array<{
        file: string;
        vFile: string;
        module: string;
        nodeCount: number;
        available: boolean;
      }>;
    } = {},
  ) {
    this.panel.webview.postMessage({
      type: 'graph',
      data,
      layout: extras.layout ?? 'hierarchy',
      message: extras.message,
      files: extras.files ?? [],
    });
  }

  private async onMessage(msg: WebviewMessage) {
    switch (msg.type) {
      case 'requestSource': {
        const vFile = msg.vFile as string;
        const id = msg.id as string;
        const kind = msg.kind as string | undefined;
        // Lean positions are (line, column) rather than byte offsets, so the
        // webview sends the declaration's full range.
        const r = (msg.range ?? {}) as {
          start?: { line: number; column: number };
          end?: { line: number; column: number };
        };
        try {
          const src = await getNodeSource(
            vFile,
            r.start?.line ?? 0,
            r.start?.column ?? 0,
            r.end?.line ?? 0,
            r.end?.column ?? 0,
            kind,
          );
          this.panel.webview.postMessage({
            type: 'source',
            id,
            text: src.text,
            startLine: src.startLine,
            vFile,
          });
        } catch (err) {
          this.panel.webview.postMessage({
            type: 'source',
            id,
            text: `// Failed to read source: ${err}`,
            startLine: 1,
            vFile,
          });
        }
        return;
      }
      case 'openInEditor': {
        const vFile = msg.vFile as string;
        const line = msg.line as number;
        this.opts.onOpenInEditor(vFile, line);
        return;
      }
      case 'listSnapshots': {
        this.panel.webview.postMessage({
          type: 'snapshotsList',
          snapshots: this.opts.loadSnapshots(),
        });
        return;
      }
      case 'saveSnapshot': {
        const all = this.opts.loadSnapshots();
        all[msg.name as string] = msg.snapshot;
        await this.opts.saveSnapshots(all);
        this.panel.webview.postMessage({ type: 'snapshotsList', snapshots: all });
        return;
      }
      case 'deleteSnapshot': {
        const all = this.opts.loadSnapshots();
        delete all[msg.name as string];
        await this.opts.saveSnapshots(all);
        this.panel.webview.postMessage({ type: 'snapshotsList', snapshots: all });
        return;
      }
    }
  }

  private async buildHtml(): Promise<string> {
    const webview = this.panel.webview;
    const mediaUri = (file: string) =>
      webview.asWebviewUri(vscode.Uri.joinPath(this.extensionUri, 'media', file));

    const scriptUri = mediaUri('webview.js');
    const stylesUri = mediaUri('styles.css');
    const grammarUri = mediaUri('lean4.tmLanguage.json');

    const nonce = makeNonce();
    const csp = [
      `default-src 'none'`,
      `style-src ${webview.cspSource} 'unsafe-inline'`,
      `script-src 'nonce-${nonce}'`,
      `img-src ${webview.cspSource} data:`,
      `font-src ${webview.cspSource}`,
      `connect-src ${webview.cspSource}`,
    ].join('; ');

    return `<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta http-equiv="Content-Security-Policy" content="${csp}" />
  <title>Lean Dependency Graph</title>
  <link rel="stylesheet" href="${stylesUri}" />
</head>
<body>
  <div id="toolbar">
    <button id="screenshot-btn" title="Hide UI chrome (focus outlines, search highlights, other toolbar items) for clean screenshots">Screenshot mode</button>
    <input id="search" type="text" placeholder="Search nodes (name, signature, module)..." />
    <div class="dropdown">
      <button id="files-btn" title="Toggle which focus files are visible">Files <span id="files-count" class="muted"></span></button>
      <div id="files-popover" class="popover hidden"></div>
    </div>
    <div class="dropdown">
      <button id="kinds-btn" title="Show / hide nodes of each kind">Kinds <span id="kinds-count" class="muted"></span></button>
      <div id="kinds-popover" class="popover hidden"></div>
    </div>
    <div class="dropdown">
      <button id="edges-btn" title="Filter edges by reference type, kind, and transitivity">Edges <span id="edges-count" class="muted"></span></button>
      <div id="edges-popover" class="popover hidden"></div>
    </div>
    <button id="refresh-btn" title="Re-run the hierarchy layout">Re-layout</button>
    <button id="collapse-all-btn" title="Collapse all expanded cards">Collapse all</button>
    <div class="dropdown">
      <button id="snapshots-btn" title="Save / load named snapshots of the current graph state">Snapshots</button>
      <div id="snapshots-popover" class="popover hidden"></div>
    </div>
    <span id="focus-status" class="focus-status hidden">
      <span id="focus-count"></span>
      <select id="focus-direction" title="Which neighbors of the focus to show">
        <option value="both">↕ both</option>
        <option value="out">→ uses (outgoing)</option>
        <option value="in">← used by (incoming)</option>
        <option value="none">∅ none (focus only)</option>
      </select>
      <button id="clear-focus-btn" title="Show all nodes (clear focus filter)">Clear focus</button>
    </span>
    <label class="cb-label" title="Layout spacing multiplier">
      Spacing
      <input type="range" id="spacing" min="0.3" max="2.5" step="0.05" value="1.0" />
      <span id="spacing-val" class="muted">1.00</span>
    </label>
    <label class="cb-label" title="Round positions to a 40px grid while dragging">
      <input type="checkbox" id="snap-grid" />
      Snap to grid
    </label>
    <span id="edge-legend" class="edge-legend" title="Edge color shows where the dependency is referenced. Filter these under Edges.">
      <span class="legend-item"><i class="legend-line legend-statement"></i>in statement</span>
      <span class="legend-item"><i class="legend-line legend-proof"></i>proof only</span>
    </span>
    <span id="message" class="muted"></span>
  </div>
  <div id="container">
    <div id="cy"></div>
    <div id="overlay"></div>
  </div>
  <script nonce="${nonce}">
    window.__LEAN_GRAMMAR_URI__ = "${grammarUri}";
  </script>
  <script nonce="${nonce}" src="${scriptUri}"></script>
</body>
</html>`;
  }
}

function makeNonce(): string {
  let n = '';
  const chars = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789';
  for (let i = 0; i < 32; i++) n += chars[Math.floor(Math.random() * chars.length)];
  return n;
}
