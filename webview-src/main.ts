/// <reference lib="dom" />
// Webview script: renders a graph where Cytoscape handles topology, layout,
// pan/zoom, and edges, while each node is rendered as an HTML card overlay
// positioned over an invisible Cytoscape anchor. Click a card to expand it
// in place (Shiki-highlighted full source). No graph reflow on expand.

import cytoscape from 'cytoscape';
import { createHighlighterCore } from 'shiki/core';
import { createJavaScriptRegexEngine } from 'shiki/engine/javascript';
import githubLight from 'shiki/themes/github-light.mjs';
import githubDark from 'shiki/themes/github-dark.mjs';

interface VsApi {
  postMessage(msg: unknown): void;
}
declare function acquireVsCodeApi(): VsApi;
declare const window: Window & { __LEAN_GRAMMAR_URI__: string };

interface GraphNode {
  id: string;
  module: string;
  ident: string;
  kind:
    | 'definition'
    | 'lemma'
    | 'inductive'
    | 'structure'
    | 'instance'
    | 'constructor'
    | 'abbreviation'
    | 'example'
    | 'external'
    | 'other';
  leanFile: string;
  range: { start: Position; end: Position };
  selectionRange: { start: Position; end: Position };
  external: boolean;
  line: number;
  signature: string;
  file: string;
}
interface Position {
  line: number;
  column: number;
}
interface GraphEdge {
  id: string;
  source: string;
  target: string;
  count: number;
  statementCount?: number;
  proofCount?: number;
}
interface GraphData {
  nodes: GraphNode[];
  edges: GraphEdge[];
}
interface FileMeta {
  file: string;
  vFile: string;
  module: string;
  nodeCount: number;
  available: boolean;
}

const vscode = acquireVsCodeApi();

// Per-kind border color (drives the small kind chip + the card border).
const KIND_COLORS: Record<GraphNode['kind'], string> = {
  definition: '#4f9cff',
  lemma: '#7ad06b',
  inductive: '#e08e3c',
  structure: '#e0b13c',
  instance: '#3cc9c0',
  constructor: '#c878d0',
  abbreviation: '#6f8fd0',
  example: '#9aa0a6',
  external: '#8a8a8a',
  other: '#9aa0a6',
};

// Per-module color palette (hash-assigned).
const MODULE_PALETTE = [
  '#5b9bd5',
  '#ed7d31',
  '#a5a5a5',
  '#ffc000',
  '#70ad47',
  '#bf9000',
  '#7030a0',
  '#c00000',
];
function moduleColor(module: string): string {
  let h = 0;
  for (let i = 0; i < module.length; i++) h = (h * 31 + module.charCodeAt(i)) | 0;
  return MODULE_PALETTE[Math.abs(h) % MODULE_PALETTE.length];
}

const COMPACT_W = 300;
const COMPACT_H = 72;
const GRID_SIZE = 40;
let snapToGrid = false;
let spacingFactor = 1.0;

let cy: cytoscape.Core | null = null;
let highlighterPromise: Promise<Awaited<ReturnType<typeof createHighlighterCore>>> | null = null;
let nodeIndex = new Map<string, GraphNode>();
let edgeIndex = new Map<string, GraphEdge>();
let cards = new Map<string, HTMLDivElement>();
const expanded = new Set<string>();
const sourceCache = new Map<string, { text: string; startLine: number }>();
let currentLayout = 'hierarchy';

// Full graph as received from the host (unfiltered). The visible cy graph is
// derived from this by applying the file include/exclude set and (when
// non-empty) a focus filter that shows only focused nodes + their direct
// neighbors.
let allData: GraphData = { nodes: [], edges: [] };
let allFiles: FileMeta[] = [];
let enabledFiles = new Set<string>(); // values are vFile absolute paths
let focusSet = new Set<string>();     // node ids
type FocusDirection = 'both' | 'out' | 'in' | 'none';
let focusDirection: FocusDirection = 'both';

// Outgoing neighbors: f → x means f references x.
// Incoming neighbors: f ← x means x references f.
let adjacencyOut = new Map<string, Set<string>>();
let adjacencyIn = new Map<string, Set<string>>();

// The authoritative set of node ids currently visible. Maintained by
// applyVisibilityIncremental. Used by layout code instead of relying on
// `cy.elements(':not(.hidden)')`, which empirically misses the filter.
let visibleNodeIds = new Set<string>();

// Edge-kind filter. Stored as a set of disallowed `${sourceKind}|${targetKind}`
// pairs — empty = show everything, which is the default.
const edgeKindDisallowed = new Set<string>();
const ALL_KINDS: GraphNode['kind'][] = [
  'definition',
  'lemma',
  'inductive',
  'structure',
  'instance',
  'constructor',
  'abbreviation',
  'example',
  'external',
  'other',
];

// Node-kind hide set. Empty = show all kinds.
const hiddenNodeKinds = new Set<GraphNode['kind']>();


interface Snapshot {
  createdAt: number;
  positions: Record<string, { x: number; y: number }>;
  focusSet: string[];
  focusDirection: FocusDirection;
  enabledFiles: string[];
  hiddenNodeKinds: string[];
  edgeKindDisallowed: string[];
  /** Absent in snapshots taken before ref-type filtering existed. */
  hiddenRefTypes?: string[];
  layout: string;
  spacingFactor: number;
  snapToGrid: boolean;
}
let allSnapshots: Record<string, Snapshot> = {};

/**
 * The single authority on whether an edge participates in the graph — used
 * for both rendering and focus-neighbor expansion.
 *
 * Keeping these in sync is the whole point: when the two disagreed, focusing
 * a theorem would pull in a definition it only uses in its proof, then
 * decline to draw the edge that justified showing it.
 */
function edgeAllowed(e: GraphEdge): boolean {
  if (!edgeAllowedBase(e)) return false;
  // Transitive reduction is layered on top of the other filters, and is
  // computed from exactly the set they admit — see refreshTransitiveEdges.
  if (hideTransitiveEdges && transitiveEdgeIds.has(e.id)) return false;
  return true;
}

/**
 * Every edge filter except the transitive reduction. Kept separate because
 * the reduction is defined *relative to* this set: hiding a kind can turn a
 * previously-redundant shortcut into the only remaining route, and it must
 * then reappear.
 */
function edgeAllowedBase(e: GraphEdge): boolean {
  if (hiddenRefTypes.has(refTypeOf(e))) return false;
  const sk = nodeIndex.get(e.source)?.kind;
  const tk = nodeIndex.get(e.target)?.kind;
  if (sk && tk && edgeKindDisallowed.has(`${sk}|${tk}`)) return false;
  return true;
}

/**
 * Recompute which edges are transitively implied. Must run after any change
 * to the other edge filters and before adjacency is rebuilt.
 */
function refreshTransitiveEdges() {
  transitiveEdgeIds = hideTransitiveEdges
    ? computeTransitiveEdges(edgeAllowedBase)
    : new Set<string>();
}

/**
 * Adjacency is built from allowed edges only, so focus expansion follows
 * exactly the edges the user can see.
 */
function rebuildAdjacency() {
  // The reduction depends on the other filters, so it is refreshed here
  // rather than at each call site — every caller needs it current.
  refreshTransitiveEdges();
  adjacencyOut = new Map();
  adjacencyIn = new Map();
  for (const e of allData.edges) {
    if (!edgeAllowed(e)) continue;
    if (!adjacencyOut.has(e.source)) adjacencyOut.set(e.source, new Set());
    adjacencyOut.get(e.source)!.add(e.target);
    if (!adjacencyIn.has(e.target)) adjacencyIn.set(e.target, new Set());
    adjacencyIn.get(e.target)!.add(e.source);
  }
}

function $(id: string): HTMLElement {
  const el = document.getElementById(id);
  if (!el) throw new Error(`#${id} not found`);
  return el;
}

function setMessage(msg: string | undefined) {
  $('message').textContent = msg ?? '';
}

function getHighlighter() {
  if (!highlighterPromise) {
    highlighterPromise = (async () => {
      const grammarRes = await fetch(window.__LEAN_GRAMMAR_URI__);
      const grammar = await grammarRes.json();
      grammar.name = 'lean';
      return createHighlighterCore({
        themes: [githubLight, githubDark],
        langs: [grammar],
        engine: createJavaScriptRegexEngine(),
      });
    })();
  }
  return highlighterPromise;
}

/**
 * How a dependency is used, derived from where its references occur.
 *
 *   statement — referenced at least once in the signature/statement. This is
 *               a structural dependency: the declaration can't even be stated
 *               without it. (Whether it ALSO appears in the proof is not a
 *               distinction worth drawing — a structural dependency is
 *               structural either way.)
 *   proof     — referenced only in the body/proof. The declaration is *about*
 *               something else and merely uses this to get there.
 *
 * Rendered as solid vs. dashed rather than a visibility filter, so a focused
 * node never pulls in a neighbour whose connecting edge is hidden.
 */
type RefType = 'statement' | 'proof';

function refTypeOf(e: GraphEdge): RefType {
  const stmt = e.statementCount ?? e.count;
  // Anything touching the statement counts as structural.
  return stmt > 0 ? 'statement' : 'proof';
}

const REF_TYPE_COLORS: Record<RefType, { light: string; dark: string }> = {
  statement: { light: '#8f9aa6', dark: '#7f8b98' },
  proof: { light: '#9db8d8', dark: '#5c7ea6' },
};

const ALL_REF_TYPES: RefType[] = ['statement', 'proof'];

/** Ref types hidden from the graph. Empty = show all. */
const hiddenRefTypes = new Set<RefType>();

/**
 * When true, edges implied by a longer path are hidden — if A→B and B→C both
 * exist, the shortcut A→C is dropped. This is the *transitive reduction* of
 * the dependency DAG, and it is what makes the hierarchy layout read as clean
 * layers instead of a fan of long-range shortcuts.
 */
let hideTransitiveEdges = false;

/**
 * Edge ids that are implied by a longer path. Recomputed whenever the graph
 * or the other edge filters change, since reduction depends on which edges
 * are present in the first place.
 */
let transitiveEdgeIds = new Set<string>();

/**
 * Compute the transitive reduction over the edges passing `baseAllowed`.
 *
 * An edge u→v is redundant iff v is reachable from u by a path of length ≥ 2.
 * The DFS below deliberately skips the direct u→v hop when seeding, otherwise
 * the edge would trivially prove its own redundancy.
 *
 * On a DAG the reduction is unique, so there is no ambiguity about which of
 * several parallel routes survives. Cycles (which shouldn't occur in a
 * dependency graph, but can via mutual recursion) are safe here: reachability
 * is computed with a visited set, and an edge on a cycle simply isn't removed
 * unless a genuine alternate path exists.
 */
function computeTransitiveEdges(baseAllowed: (e: GraphEdge) => boolean): Set<string> {
  const adj = new Map<string, string[]>();
  for (const e of allData.edges) {
    if (!baseAllowed(e)) continue;
    if (e.source === e.target) continue;
    const list = adj.get(e.source);
    if (list) list.push(e.target);
    else adj.set(e.source, [e.target]);
  }

  const redundant = new Set<string>();
  for (const e of allData.edges) {
    if (!baseAllowed(e) || e.source === e.target) continue;
    // Seed with every successor of `source` except `target` itself, then see
    // whether `target` is reachable from there.
    const seen = new Set<string>();
    const stack: string[] = [];
    for (const s of adj.get(e.source) ?? []) {
      if (s === e.target) continue;
      if (!seen.has(s)) {
        seen.add(s);
        stack.push(s);
      }
    }
    let found = false;
    while (stack.length > 0) {
      const cur = stack.pop()!;
      if (cur === e.target) {
        found = true;
        break;
      }
      for (const n of adj.get(cur) ?? []) {
        if (!seen.has(n)) {
          seen.add(n);
          stack.push(n);
        }
      }
    }
    if (found) redundant.add(e.id);
  }
  return redundant;
}

function isDarkTheme(): boolean {
  return (
    document.body.classList.contains('vscode-dark') ||
    document.body.classList.contains('vscode-high-contrast')
  );
}

function buildGraph(data: GraphData, layoutName: string) {
  nodeIndex = new Map(data.nodes.map((n) => [n.id, n]));
  edgeIndex = new Map(data.edges.map((e) => [e.id, e]));

  if (cy) {
    cy.destroy();
    cy = null;
  }
  const overlay = $('overlay');
  overlay.innerHTML = '';
  cards.clear();
  expanded.clear();

  cy = cytoscape({
    container: $('cy'),
    elements: [
      ...data.nodes.map((n) => ({
        data: { id: n.id },
      })),
      ...data.edges.map((e) => ({
        data: {
          id: e.id,
          source: e.source,
          target: e.target,
          count: e.count,
          statementCount: e.statementCount ?? e.count,
          proofCount: e.proofCount ?? 0,
          refType: refTypeOf(e),
        },
      })),
    ],
    style: [
      {
        selector: 'node',
        style: {
          // Invisible anchor; the HTML overlay is the visible card.
          'background-opacity': 0,
          'border-opacity': 0,
          'text-opacity': 0,
          width: COMPACT_W,
          height: COMPACT_H,
          shape: 'round-rectangle',
        } as cytoscape.Css.Node,
      },
      {
        selector: 'edge',
        style: {
          width: 'mapData(count, 1, 10, 1.4, 4)',
          'line-color': isDarkTheme() ? '#6a6a6a' : '#bfbfbf',
          'target-arrow-color': isDarkTheme() ? '#6a6a6a' : '#bfbfbf',
          'target-arrow-shape': 'triangle',
          'arrow-scale': 1.3,
          // Straight edges always meet the rectangle boundary cleanly. Bezier
          // approximates this and visibly under-shoots over long distances.
          'curve-style': 'straight',
          'target-endpoint': 'outside-to-node',
          'source-endpoint': 'outside-to-node',
          opacity: 0.9,
        } as cytoscape.Css.Edge,
      },
      // Color by how the dependency is referenced. Proof-only edges are also
      // dashed, so the distinction survives for colorblind viewers and in
      // grayscale screenshots.
      {
        selector: 'edge[refType = "statement"]',
        style: {
          'line-color': isDarkTheme()
            ? REF_TYPE_COLORS.statement.dark
            : REF_TYPE_COLORS.statement.light,
          'target-arrow-color': isDarkTheme()
            ? REF_TYPE_COLORS.statement.dark
            : REF_TYPE_COLORS.statement.light,
        } as cytoscape.Css.Edge,
      },
      {
        selector: 'edge[refType = "proof"]',
        style: {
          'line-color': isDarkTheme()
            ? REF_TYPE_COLORS.proof.dark
            : REF_TYPE_COLORS.proof.light,
          'target-arrow-color': isDarkTheme()
            ? REF_TYPE_COLORS.proof.dark
            : REF_TYPE_COLORS.proof.light,
          'line-style': 'dashed',
          'line-dash-pattern': [6, 3],
        } as cytoscape.Css.Edge,
      },
      {
        selector: 'edge.dim',
        style: { opacity: 0.15 } as cytoscape.Css.Edge,
      },
      {
        // Hidden via file-filter — excluded from rendering AND from layout.
        selector: '.hidden',
        style: { display: 'none' } as cytoscape.Css.Node,
      },
    ],
    layout: { name: 'preset' } as cytoscape.LayoutOptions,
    wheelSensitivity: 0.2,
  });

  // Build a card div per node and attach to overlay.
  for (const n of data.nodes) {
    const card = document.createElement('div');
    card.className = 'card';
    card.dataset.id = n.id;
    card.style.borderColor = KIND_COLORS[n.kind];
    card.style.setProperty('--module-color', moduleColor(n.module));
    card.innerHTML = renderCompact(n);
    applyCompactClass(card, n);
    attachDragAndClick(card, n.id);
    attachWheelForward(card);
    overlay.appendChild(card);
    cards.set(n.id, card);
  }

  cy.on('pan zoom position', syncOverlay);
  cy.on('layoutstop', syncOverlay);
  cy.on('tap', (evt) => {
    if (evt.target === cy) {
      // Click background → collapse all and clear search dim.
      collapseAll();
      cy?.elements().removeClass('dim');
      $('overlay').classList.remove('search-active');
    }
  });
  // Initial sync (cytoscape may need a tick to lay out)
  syncOverlay();
}

function renderCompact(n: GraphNode): string {
  const kindLabel = kindLabelFor(n.kind);
  const sig = escapeHtml(n.signature || `${n.kind} ${n.ident}`);
  const sigLine = `<div class="card-sig">${sig}</div>`;
  return `
    <div class="card-file" title="${escapeHtml(n.leanFile)}">${escapeHtml(fileLabel(n))}</div>
    <div class="card-head">
      <span class="kind-chip" style="background:${KIND_COLORS[n.kind]}">${kindLabel}</span>
      <span class="card-name">${escapeHtml(n.ident)}</span>
    </div>
    ${sigLine}
  `;
}

function fileLabel(n: GraphNode): string {
  // External nodes carry their defining module in `file` rather than a path.
  return n.file.replace(/\.lean$/i, '');
}

function applyCompactClass(card: HTMLDivElement, _n: GraphNode) {
  card.classList.remove('compact-no-sig');
}

function kindLabelFor(kind: GraphNode['kind']): string {
  // `kind` can be the string "constructor", which resolves against
  // Object.prototype on a plain object literal — so a missing entry would
  // yield a function rather than undefined and defeat the ?? fallback.
  return Object.prototype.hasOwnProperty.call(SHORT_KIND, kind)
    ? SHORT_KIND[kind]
    : 'Other';
}

function syncOverlay() {
  if (!cy) return;
  const pan = cy.pan();
  const zoom = cy.zoom();
  cy.nodes().forEach((node) => {
    const card = cards.get(node.id());
    if (!card) return;
    const pos = node.position();
    const cx = pos.x * zoom + pan.x;
    const cy_ = pos.y * zoom + pan.y;
    // Compute scaled top-left directly. Using `translate(-50%,-50%)` mixed
    // with `scale()` causes drift because the percentage is computed in
    // unscaled dimensions while the scale is applied last in the chain.
    const w = card.offsetWidth;
    const h = card.offsetHeight;
    const left = cx - (w * zoom) / 2;
    const top = cy_ - (h * zoom) / 2;
    card.style.transform = `translate(${left}px, ${top}px) scale(${zoom})`;
  });
}

/**
 * The hierarchy layout is the only layout. Kept as a function so the
 * "Re-layout" button and post-filter refreshes have a single entry point.
 */
function applyLayout(_name?: string) {
  if (!cy) return;
  runHierarchyLayout();
}

/**
 * Layered DAG layout (Sugiyama-style barycenter + compact).
 *
 * Step 1: assign each node a "level" = longest path from a root (root = no
 *   incoming edges in the visible subgraph). Level 0 sits at the top of
 *   the panel; deeper levels go down.
 * Step 2: iteratively refine each row's x positions. Each node's *desired*
 *   x is the barycenter (average) of its parents (sweeping top-down) or
 *   children (sweeping bottom-up). Each row is then COMPACTED so adjacent
 *   nodes are at least COL_WIDTH apart, while staying as close to their
 *   desired x as possible. Multiple passes converge.
 *
 * Crucially, positions are NOT snapped to a fixed grid like `i * COL_WIDTH`.
 * They sit at their averaged barycenter, then slide minimally to resolve
 * overlap. So a theorem with two children H1, H2 ends up at
 * (H1.x + H2.x) / 2 — directly above the midpoint — instead of at slot 0.
 */
function runHierarchyLayout() {
  if (!cy) return;
  const visNodes = cy.nodes().filter((n) => visibleNodeIds.has(n.id()));
  const visEdges = cy.edges().filter(
    (e) =>
      visibleNodeIds.has(e.source().id()) && visibleNodeIds.has(e.target().id()),
  );
  if (visNodes.empty()) {
    console.warn('[hierarchy] no visible nodes');
    return;
  }

  const ids = visNodes.map((n) => n.id());
  const idSet = new Set(ids);
  const out = new Map<string, string[]>();
  const inn = new Map<string, string[]>();
  for (const id of ids) {
    out.set(id, []);
    inn.set(id, []);
  }
  visEdges.forEach((e) => {
    const s = e.source().id();
    const t = e.target().id();
    if (!idSet.has(s) || !idSet.has(t) || s === t) return;
    out.get(s)!.push(t);
    inn.get(t)!.push(s);
  });

  // Step 1: longest-path levels via Kahn topo sort.
  const level = new Map<string, number>();
  const inDegRem = new Map<string, number>();
  for (const id of ids) inDegRem.set(id, inn.get(id)!.length);
  const queue: string[] = [];
  for (const id of ids) {
    if (inDegRem.get(id) === 0) {
      queue.push(id);
      level.set(id, 0);
    }
  }
  let head = 0;
  while (head < queue.length) {
    const id = queue[head++];
    const lvl = level.get(id)!;
    for (const succ of out.get(id)!) {
      const cand = lvl + 1;
      if ((level.get(succ) ?? -1) < cand) level.set(succ, cand);
      const nd = inDegRem.get(succ)! - 1;
      inDegRem.set(succ, nd);
      if (nd === 0) queue.push(succ);
    }
  }
  // Cycles → park one row below the max well-formed level.
  let maxLevel = 0;
  level.forEach((v) => {
    if (v > maxLevel) maxLevel = v;
  });
  for (const id of ids) if (!level.has(id)) level.set(id, maxLevel + 1);
  level.forEach((v) => {
    if (v > maxLevel) maxLevel = v;
  });

  // Longest-path layering pins every node to its TOPMOST legal row, which
  // leaves nodes floating far above their nearest child — e.g. a def at
  // level 1 whose only user sits at level 7, trailing six empty rows of
  // dangling edge.
  //
  // Sink each node to just above its highest child, processing bottom-up so
  // a node never sinks past a parent that hasn't settled yet. Sources (no
  // outgoing edges) stay put: nothing below them to hug.
  const sinkOrder = ids
    .slice()
    .sort((a, b) => level.get(b)! - level.get(a)!);
  for (const id of sinkOrder) {
    const children = out.get(id)!;
    if (children.length === 0) continue; // leaf: nothing to hug
    let minChild = Infinity;
    for (const c of children) {
      const cl = level.get(c)!;
      if (cl < minChild) minChild = cl;
    }
    if (!Number.isFinite(minChild)) continue;
    const target = minChild - 1;
    // Only ever move DOWN, and never past a parent.
    if (target > level.get(id)!) {
      let maxParent = -Infinity;
      for (const p of inn.get(id)!) {
        const pl = level.get(p)!;
        if (pl > maxParent) maxParent = pl;
      }
      const floor = Number.isFinite(maxParent) ? maxParent + 1 : 0;
      level.set(id, Math.max(floor, target));
    }
  }

  const byLevel = new Map<number, string[]>();
  for (const id of ids) {
    const lvl = level.get(id)!;
    if (!byLevel.has(lvl)) byLevel.set(lvl, []);
    byLevel.get(lvl)!.push(id);
  }
  const sortedLevels = [...byLevel.keys()].sort((a, b) => a - b);

  const ROW_HEIGHT = 110 * spacingFactor;
  const COL_WIDTH = 310 * spacingFactor;

  // Partition into weakly-connected components.
  //
  // Without this, every row is re-centered around x=0 independently, so
  // unrelated subtrees are stacked on top of each other at the origin and a
  // node with no edges at all lands dead-center — which reads as a "root
  // floating far off to the side" once the connected part drifts away.
  // Lean files hit this constantly: namespaces group several independent
  // developments (plus isolated `example`s) into one module, where a Coq
  // .v file usually held one connected development.
  //
  // Each component is laid out on its own, then packed left-to-right.
  const componentOf = new Map<string, number>();
  let componentCount = 0;
  for (const id of ids) {
    if (componentOf.has(id)) continue;
    const stack = [id];
    componentOf.set(id, componentCount);
    while (stack.length > 0) {
      const cur = stack.pop()!;
      for (const nb of [...out.get(cur)!, ...inn.get(cur)!]) {
        if (!componentOf.has(nb)) {
          componentOf.set(nb, componentCount);
          stack.push(nb);
        }
      }
    }
    componentCount++;
  }

  // Order components by size (largest first) so the main development is
  // leftmost and stable across refreshes, with singletons trailing.
  const componentIds: string[][] = Array.from({ length: componentCount }, () => []);
  for (const id of ids) componentIds[componentOf.get(id)!].push(id);
  const componentOrder = componentIds
    .map((members, idx) => ({ idx, members }))
    .sort((a, b) => b.members.length - a.members.length || a.members[0].localeCompare(b.members[0]));

  // Initial x: spread alphabetically around 0 within each (component, row).
  const xPos = new Map<string, number>();
  for (const { members } of componentOrder) {
    const memberSet = new Set(members);
    for (const lvl of sortedLevels) {
      const lvlIds = (byLevel.get(lvl) ?? [])
        .filter((id) => memberSet.has(id))
        .sort((a, b) => {
          const ai = nodeIndex.get(a)?.ident ?? a;
          const bi = nodeIndex.get(b)?.ident ?? b;
          return ai.localeCompare(bi);
        });
      const totalW = (lvlIds.length - 1) * COL_WIDTH;
      lvlIds.forEach((id, i) => xPos.set(id, -totalW / 2 + i * COL_WIDTH));
    }
  }

  // Compact a row to its desired x while honoring min spacing. Two sweeps:
  //   left→right: x[i] = max(want, prev + COL_WIDTH)
  //   right→left: pull each x left toward its desire if there's slack
  //               (without violating x[i+1] - x[i] >= COL_WIDTH)
  // Then re-center the row around 0 to keep the whole layout symmetric.
  function compactRow(lvlIds: string[], desired: Map<string, number>) {
    const sorted = lvlIds.slice().sort((a, b) => desired.get(a)! - desired.get(b)!);
    const placed = new Map<string, number>();
    let prev = -Infinity;
    for (const id of sorted) {
      const want = desired.get(id)!;
      const x = Math.max(want, prev + COL_WIDTH);
      placed.set(id, x);
      prev = x;
    }
    let next = Infinity;
    for (let i = sorted.length - 1; i >= 0; i--) {
      const id = sorted[i];
      const want = desired.get(id)!;
      const cur = placed.get(id)!;
      const allowed = next - COL_WIDTH;
      const x = Math.max(Math.min(cur, allowed), want);
      placed.set(id, x);
      next = x;
    }
    let sum = 0;
    placed.forEach((v) => (sum += v));
    const mean = sum / placed.size;
    placed.forEach((v, k) => placed.set(k, v - mean));
    for (const [id, x] of placed) xPos.set(id, x);
  }

  // Step 2: alternating barycenter passes, run independently per component
  // so an unrelated subtree never pulls on this one's centering.
  for (const { members } of componentOrder) {
    const memberSet = new Set(members);
    const rowsFor = (lvl: number) => (byLevel.get(lvl) ?? []).filter((id) => memberSet.has(id));

    for (let pass = 0; pass < 12; pass++) {
      // Top-down: each row's desired x = avg parent x.
      for (const lvl of sortedLevels) {
        if (lvl === sortedLevels[0]) continue; // no parents
        const lvlIds = rowsFor(lvl);
        if (lvlIds.length === 0) continue;
        const desired = new Map<string, number>();
        for (const id of lvlIds) {
          const ps = inn.get(id)!;
          if (ps.length > 0) {
            let s = 0;
            for (const p of ps) s += xPos.get(p)!;
            desired.set(id, s / ps.length);
          } else {
            desired.set(id, xPos.get(id)!);
          }
        }
        compactRow(lvlIds, desired);
      }
      // Bottom-up: each row's desired x = avg child x.
      for (let i = sortedLevels.length - 1; i >= 0; i--) {
        const lvl = sortedLevels[i];
        const lvlIds = rowsFor(lvl);
        if (lvlIds.length === 0) continue;
        const desired = new Map<string, number>();
        for (const id of lvlIds) {
          const cs = out.get(id)!;
          if (cs.length > 0) {
            let s = 0;
            for (const c of cs) s += xPos.get(c)!;
            desired.set(id, s / cs.length);
          } else {
            desired.set(id, xPos.get(id)!);
          }
        }
        compactRow(lvlIds, desired);
      }
    }
  }

  // Step 3: pack components left-to-right. Each was centered on x=0
  // independently, so without this they'd sit on top of one another.
  const COMPONENT_GAP = COL_WIDTH * 0.75;
  let cursor = 0;
  for (const { members } of componentOrder) {
    let minX = Infinity;
    let maxX = -Infinity;
    for (const id of members) {
      const x = xPos.get(id)!;
      if (x < minX) minX = x;
      if (x > maxX) maxX = x;
    }
    const shift = cursor - minX;
    for (const id of members) xPos.set(id, xPos.get(id)! + shift);
    cursor += maxX - minX + COL_WIDTH + COMPONENT_GAP;
  }

  // Re-center the whole packed layout around x=0.
  const totalSpan = cursor - COL_WIDTH - COMPONENT_GAP;
  for (const id of ids) xPos.set(id, xPos.get(id)! - totalSpan / 2);

  // Lift each component so its own topmost level sits at y=0. A component
  // whose shallowest node is at global level 3 would otherwise float three
  // empty rows down for no reason.
  const componentTop = new Map<number, number>();
  for (const id of ids) {
    const c = componentOf.get(id)!;
    const lvl = level.get(id)!;
    if (lvl < (componentTop.get(c) ?? Infinity)) componentTop.set(c, lvl);
  }

  const positions = new Map<string, { x: number; y: number }>();
  for (const id of ids) {
    const lvl = level.get(id)! - componentTop.get(componentOf.get(id)!)!;
    positions.set(id, { x: xPos.get(id)!, y: lvl * ROW_HEIGHT });
  }

  console.log(
    `[hierarchy] ${ids.length} visible nodes across ${sortedLevels.length} levels — applying positions`,
  );

  cy.batch(() => {
    positions.forEach((pos, id) => {
      const n = cy!.getElementById(id);
      if (n.length > 0) n.position(pos);
    });
  });
  fitVisibleWithZoomCap();
  syncOverlay();
}

function fitVisibleWithZoomCap() {
  if (!cy) return;
  const visible = cy.nodes().filter((n) => visibleNodeIds.has(n.id()));
  if (visible.empty()) return;
  cy.fit(visible, 60);
  if (cy.zoom() > 1.0) {
    cy.zoom({
      level: 1.0,
      renderedPosition: {
        x: (cy.container() as HTMLElement).clientWidth / 2,
        y: (cy.container() as HTMLElement).clientHeight / 2,
      },
    });
    cy.center(visible);
  }
}

async function toggleExpanded(id: string) {
  const card = cards.get(id);
  const node = nodeIndex.get(id);
  if (!card || !node) return;

  if (expanded.has(id)) {
    // Collapse
    expanded.delete(id);
    card.classList.remove('expanded');
    card.innerHTML = renderCompact(node);
    applyCompactClass(card, node);
    resizeCyNode(id, COMPACT_W, COMPACT_H);
    return;
  }

  // Expand
  expanded.add(id);
  card.classList.add('expanded');
  card.classList.remove('compact-no-sig');
  // Optimistic skeleton while we fetch + highlight
  card.innerHTML = renderExpandedSkeleton(node);
  // Bring expanded card to front
  card.style.zIndex = String(100 + expanded.size);

  // Fetch source if not cached
  let source = sourceCache.get(id);
  if (!source) {
    source = await requestSource(id, node);
    sourceCache.set(id, source);
  }
  const html = await highlightSource(source.text);
  card.innerHTML = renderExpanded(node, html, source.startLine);
  attachExpandedHandlers(card, node, source.startLine);
  // Resize the underlying anchor so drags work over the whole expanded area
  // (and edges connect to its boundary instead of clipping through the card).
  // Use a microtask to read the rendered size after innerHTML assignment.
  requestAnimationFrame(() => {
    const w = card.offsetWidth;
    const h = card.offsetHeight;
    resizeCyNode(id, w, h);
  });
}

function renderExpandedSkeleton(n: GraphNode): string {
  return `
    <div class="card-file" title="${escapeHtml(n.leanFile)}">${escapeHtml(fileLabel(n))}</div>
    <div class="card-head">
      <span class="kind-chip" style="background:${KIND_COLORS[n.kind]}">${kindLabelFor(n.kind)}</span>
      <span class="card-name">${escapeHtml(n.ident)}</span>
      <button class="card-collapse" title="Collapse">×</button>
    </div>
    <div class="card-body loading">Loading source…</div>
  `;
}

function renderExpanded(n: GraphNode, codeHtml: string, _startLine: number): string {
  return `
    <div class="card-file" title="${escapeHtml(n.leanFile)}">${escapeHtml(fileLabel(n))}</div>
    <div class="card-head">
      <span class="kind-chip" style="background:${KIND_COLORS[n.kind]}">${kindLabelFor(n.kind)}</span>
      <span class="card-name">${escapeHtml(n.ident)}</span>
      <button class="card-open" title="Open in editor">↗</button>
      <button class="card-collapse" title="Collapse">×</button>
    </div>
    <div class="card-body">${codeHtml}</div>
  `;
}

// Drag/click handler: convert pointer movement on the card into Cytoscape
// node-position updates. A movement under DRAG_THRESHOLD pixels counts as a
// click and toggles expansion. Buttons inside the card opt out.
const DRAG_THRESHOLD = 4;

function attachDragAndClick(card: HTMLDivElement, nodeId: string) {
  card.addEventListener('pointerdown', (ev) => {
    if (ev.button !== 0) return; // left button only
    const target = ev.target as HTMLElement;
    // Don't initiate drag on action buttons inside the card.
    if (target.closest('button')) return;
    // Allow native text selection inside the expanded source body.
    if (target.closest('.card-body')) return;
    if (!cy) return;
    const node = cy.getElementById(nodeId);
    if (!node || node.empty()) return;

    const startScreenX = ev.clientX;
    const startScreenY = ev.clientY;
    const startPos = { ...node.position() };
    const zoom = cy.zoom();
    let dragging = false;

    card.setPointerCapture(ev.pointerId);
    ev.preventDefault();

    const onMove = (mv: PointerEvent) => {
      const dx = mv.clientX - startScreenX;
      const dy = mv.clientY - startScreenY;
      if (!dragging && Math.hypot(dx, dy) >= DRAG_THRESHOLD) {
        dragging = true;
        card.classList.add('dragging');
      }
      if (dragging) {
        let nx = startPos.x + dx / zoom;
        let ny = startPos.y + dy / zoom;
        if (snapToGrid) {
          nx = Math.round(nx / GRID_SIZE) * GRID_SIZE;
          ny = Math.round(ny / GRID_SIZE) * GRID_SIZE;
        }
        node.position({ x: nx, y: ny });
        // syncOverlay runs from cy's `position` event; nothing else to do.
      }
    };

    const onUp = (up: PointerEvent) => {
      card.releasePointerCapture(ev.pointerId);
      card.removeEventListener('pointermove', onMove);
      card.removeEventListener('pointerup', onUp);
      card.removeEventListener('pointercancel', onUp);
      if (!dragging) {
        // Click. Shift = toggle focus; plain click = expand.
        if (up.shiftKey) {
          toggleFocus(nodeId);
        } else {
          toggleExpanded(nodeId);
        }
      } else {
        card.classList.remove('dragging');
      }
      up.stopPropagation();
    };

    card.addEventListener('pointermove', onMove);
    card.addEventListener('pointerup', onUp);
    card.addEventListener('pointercancel', onUp);
  });

  // Suppress the native click — pointerup handles the click case.
  card.addEventListener('click', (ev) => ev.stopPropagation());
}

/**
 * Forward wheel events from a card to the Cytoscape canvas, so wheel-zoom
 * works even when the cursor is hovering a card. We compute the new zoom
 * level around the cursor's position over the cy container.
 */
function attachWheelForward(card: HTMLDivElement) {
  card.addEventListener(
    'wheel',
    (ev) => {
      if (!cy) return;
      // If the wheel is over a scrollable card body, let the browser scroll.
      const target = ev.target as HTMLElement;
      const inBody = target.closest('.card-body') as HTMLElement | null;
      if (inBody) {
        const canScroll = inBody.scrollHeight > inBody.clientHeight;
        if (canScroll) return;
      }
      const containerEl = cy.container() as HTMLElement | null;
      if (!containerEl) return;
      ev.preventDefault();
      const rect = containerEl.getBoundingClientRect();
      const renderedPosition = {
        x: ev.clientX - rect.left,
        y: ev.clientY - rect.top,
      };
      // Match cytoscape's default wheelSensitivity 0.2 feel reasonably well.
      const factor = Math.pow(1.1, -ev.deltaY * 0.01);
      const newZoom = Math.max(0.05, Math.min(8, cy.zoom() * factor));
      cy.zoom({ level: newZoom, renderedPosition });
    },
    { passive: false },
  );
}

function attachExpandedHandlers(card: HTMLDivElement, n: GraphNode, line: number) {
  const open = card.querySelector('.card-open') as HTMLButtonElement | null;
  open?.addEventListener('click', (ev) => {
    ev.stopPropagation();
    vscode.postMessage({ type: 'openInEditor', vFile: n.leanFile, line });
  });
  const collapse = card.querySelector('.card-collapse') as HTMLButtonElement | null;
  collapse?.addEventListener('click', (ev) => {
    ev.stopPropagation();
    toggleExpanded(n.id);
  });
}

const pending = new Map<string, (s: { text: string; startLine: number }) => void>();
function requestSource(id: string, n: GraphNode): Promise<{ text: string; startLine: number }> {
  return new Promise((resolve) => {
    const reqId = `${id}@${Date.now()}-${Math.random().toString(36).slice(2)}`;
    pending.set(reqId, resolve);
    vscode.postMessage({
      type: 'requestSource',
      id: reqId,
      vFile: n.leanFile,
      range: n.range,
      kind: n.kind,
    });
  });
}

async function highlightSource(text: string): Promise<string> {
  try {
    const h = await getHighlighter();
    const themeName = isDarkTheme() ? 'github-dark' : 'github-light';
    return h.codeToHtml(text, { lang: 'lean', theme: themeName });
  } catch {
    return `<pre>${escapeHtml(text)}</pre>`;
  }
}

function resizeCyNode(id: string, w: number, h: number) {
  if (!cy) return;
  const n = cy.getElementById(id);
  if (!n || n.empty()) return;
  // Cytoscape supports per-node style override via `.style({...})`.
  n.style({ width: w, height: h });
  // Setting style does not trigger a position event; force a re-sync.
  syncOverlay();
}

function collapseAll() {
  for (const id of [...expanded]) {
    toggleExpanded(id);
  }
}

function setupSearch() {
  const input = $('search') as HTMLInputElement;
  input.addEventListener('input', () => {
    if (!cy) return;
    const q = input.value.trim().toLowerCase();
    const overlay = $('overlay');
    if (q.length === 0) {
      cy.elements().removeClass('dim');
      overlay.classList.remove('search-active');
      cards.forEach((c) => c.classList.remove('match', 'nomatch'));
      return;
    }
    overlay.classList.add('search-active');
    const matches = cy.nodes().filter((n) => {
      const node = nodeIndex.get(n.id());
      if (!node) return false;
      return (
        node.ident.toLowerCase().includes(q) ||
        node.signature.toLowerCase().includes(q) ||
        node.module.toLowerCase().includes(q)
      );
    });
    const matchedIds = new Set(matches.map((n) => n.id()));
    cy.edges().forEach((e) => {
      const isOnPath = matchedIds.has(e.source().id()) && matchedIds.has(e.target().id());
      if (isOnPath) e.removeClass('dim');
      else e.addClass('dim');
    });
    cards.forEach((c, id) => {
      if (matchedIds.has(id)) {
        c.classList.add('match');
        c.classList.remove('nomatch');
      } else {
        c.classList.remove('match');
        c.classList.add('nomatch');
      }
    });
  });
}

function setupLayoutSelect() {
  $('refresh-btn').addEventListener('click', () => applyLayout());
  $('collapse-all-btn').addEventListener('click', () => collapseAll());
  const spacing = $('spacing') as HTMLInputElement;
  const spacingVal = $('spacing-val');
  spacing.addEventListener('input', () => {
    spacingFactor = parseFloat(spacing.value);
    spacingVal.textContent = spacingFactor.toFixed(2);
  });
  // No auto-relayout on slider drag — re-layout on release (change event).
  spacing.addEventListener('change', () => {
    applyLayout(currentLayout);
  });
  const snap = $('snap-grid') as HTMLInputElement;
  snap.addEventListener('change', () => {
    snapToGrid = snap.checked;
    if (snapToGrid && cy) {
      // Snap all current node positions when first enabled.
      cy.nodes().forEach((n) => {
        const p = n.position();
        n.position({
          x: Math.round(p.x / GRID_SIZE) * GRID_SIZE,
          y: Math.round(p.y / GRID_SIZE) * GRID_SIZE,
        });
      });
    }
  });
}

function escapeHtml(s: string): string {
  return s
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

window.addEventListener('message', (ev) => {
  const m = ev.data;
  if (!m || typeof m !== 'object') return;
  switch (m.type) {
    case 'graph': {
      sourceCache.clear();
      focusSet.clear();
      allData = m.data as GraphData;
      // edgeAllowed() consults node kinds, so the indexes must exist before
      // adjacency is built. rebuildFromScratch() → buildGraph() repopulates
      // them, but adjacency is needed before that for the popovers.
      nodeIndex = new Map(allData.nodes.map((n) => [n.id, n]));
      edgeIndex = new Map(allData.edges.map((e) => [e.id, e]));
      rebuildAdjacency();
      const incoming: FileMeta[] = m.files ?? [];
      // Preserve existing on/off state for files that are still configured;
      // newly-added files default to enabled.
      const previouslyKnown = new Set(allFiles.map((f) => f.vFile));
      allFiles = incoming;
      for (const f of incoming) {
        if (!previouslyKnown.has(f.vFile)) enabledFiles.add(f.vFile);
      }
      // Drop entries for files that are no longer configured.
      enabledFiles = new Set(
        [...enabledFiles].filter((p) => incoming.some((f) => f.vFile === p)),
      );
      // First-time init: enable all.
      if (allFiles.length > 0 && enabledFiles.size === 0 && !previouslyKnown.size) {
        for (const f of incoming) enabledFiles.add(f.vFile);
      }
      renderFilesPopover();
      renderKindsPopover();
      renderEdgesPopover();
      rebuildFromScratch();
      setMessage(m.message);
      return;
    }
    case 'snapshotsList': {
      allSnapshots = (m.snapshots ?? {}) as Record<string, Snapshot>;
      renderSnapshotsPopover();
      return;
    }
    case 'source': {
      const cb = pending.get(m.id);
      if (cb) {
        pending.delete(m.id);
        cb({ text: m.text, startLine: m.startLine });
      }
      return;
    }
  }
});

/**
 * Apply the combined file + focus filter incrementally. Hides cy nodes/edges
 * via `.hidden` class and overlay cards via display:none. Does NOT re-run
 * layout, so existing positions are preserved.
 *
 * A node is visible iff:
 *   - its file is enabled, AND
 *   - either focusSet is empty, OR the node is in focusSet, OR the node has
 *     an edge to some node in focusSet.
 */
function applyVisibilityIncremental() {
  if (!cy) return;

  // Compute "from focus" candidate set respecting direction.
  // 'none' = focus only (no neighbor expansion)
  // 'out'  = focus + nodes the focus references
  // 'in'   = focus + nodes that reference the focus
  // 'both' = focus + both
  const fromFocus = new Set<string>(focusSet);
  if (focusSet.size > 0 && focusDirection !== 'none') {
    for (const f of focusSet) {
      if (focusDirection === 'out' || focusDirection === 'both') {
        const out = adjacencyOut.get(f);
        if (out) for (const x of out) fromFocus.add(x);
      }
      if (focusDirection === 'in' || focusDirection === 'both') {
        const inn = adjacencyIn.get(f);
        if (inn) for (const x of inn) fromFocus.add(x);
      }
    }
  }

  // Intersect with file + node-kind filters.
  const visibleIds = new Set<string>();
  for (const n of allData.nodes) {
    // External (imported) nodes belong to no focus file, so the per-file
    // toggle doesn't apply to them.
    if (!n.external && !enabledFiles.has(n.leanFile)) continue;
    if (hiddenNodeKinds.has(n.kind)) continue;
    if (focusSet.size === 0 || fromFocus.has(n.id)) visibleIds.add(n.id);
  }

  cy.batch(() => {
    cy!.nodes().forEach((cn) => {
      if (visibleIds.has(cn.id())) cn.removeClass('hidden');
      else cn.addClass('hidden');
    });
    cy!.edges().forEach((e) => {
      const endpointsVisible =
        visibleIds.has(e.source().id()) && visibleIds.has(e.target().id());
      if (!endpointsVisible) {
        e.addClass('hidden');
        return;
      }
      // Same predicate that built the adjacency used for focus expansion.
      const model = edgeIndex.get(e.id());
      if (model && !edgeAllowed(model)) {
        e.addClass('hidden');
        return;
      }
      e.removeClass('hidden');
    });
  });
  cards.forEach((card, id) => {
    card.style.display = visibleIds.has(id) ? '' : 'none';
    if (focusSet.has(id)) card.classList.add('focused');
    else card.classList.remove('focused');
  });
  // Publish for layout code to filter directly (Cytoscape's `:not(.foo)`
  // selector is not supported, so we don't rely on it).
  visibleNodeIds = visibleIds;
  updateFocusStatus();
  syncOverlay();
}

function updateFocusStatus() {
  const status = $('focus-status');
  const count = $('focus-count');
  if (focusSet.size === 0) {
    status.classList.add('hidden');
  } else {
    status.classList.remove('hidden');
    count.textContent = `Focus: ${focusSet.size} node${focusSet.size === 1 ? '' : 's'}`;
  }
}

function clearFocus() {
  focusSet.clear();
  applyVisibilityIncremental();
}

function toggleFocus(nodeId: string) {
  if (focusSet.has(nodeId)) focusSet.delete(nodeId);
  else focusSet.add(nodeId);
  applyVisibilityIncremental();
}

/**
 * Initial build (or full rebuild after a host-side refresh): construct the
 * graph from scratch and run layout once. Subsequent file toggles use the
 * incremental path above.
 */
function rebuildFromScratch() {
  // Build with ALL nodes so positions are assigned to every focus-file node.
  // Filtering is then applied via `.hidden` without re-laying out.
  buildGraph(allData, currentLayout);
  // Cytoscape is initialised with a 'preset' layout (no auto-placement), so
  // the hierarchy pass must run explicitly. Visibility first: the layout only
  // positions nodes that survive filtering.
  applyVisibilityIncremental();
  applyLayout();
}

function renderFilesPopover() {
  const pop = $('files-popover');
  pop.innerHTML = '';
  const total = allFiles.length;
  const enabledCount = allFiles.filter((f) => enabledFiles.has(f.vFile)).length;
  $('files-count').textContent = total === 0 ? '' : `(${enabledCount}/${total})`;

  if (total === 0) {
    pop.innerHTML = `<div class="file-row muted">No focus files configured.<br/>Set <code>rocqGraph.focusFiles</code> in settings.</div>`;
    return;
  }

  // Header with all-on / all-off shortcuts
  const header = document.createElement('div');
  header.className = 'file-row file-header';
  header.innerHTML = `
    <button class="link-btn" data-action="all">All</button>
    <button class="link-btn" data-action="none">None</button>
  `;
  header.querySelector('[data-action="all"]')?.addEventListener('click', () => {
    enabledFiles = new Set(allFiles.map((f) => f.vFile));
    renderFilesPopover();
    applyVisibilityIncremental();
  });
  header.querySelector('[data-action="none"]')?.addEventListener('click', () => {
    enabledFiles.clear();
    renderFilesPopover();
    applyVisibilityIncremental();
  });
  pop.appendChild(header);

  for (const f of allFiles) {
    const row = document.createElement('label');
    row.className = 'file-row';
    if (!f.available) row.classList.add('unavailable');
    const checked = enabledFiles.has(f.vFile);
    row.innerHTML = `
      <input type="checkbox" ${checked ? 'checked' : ''} ${f.available ? '' : 'disabled'} />
      <span class="file-name">${escapeHtml(f.file)}</span>
      <span class="file-meta">${f.available ? `${f.nodeCount} node${f.nodeCount === 1 ? '' : 's'}` : 'no .glob'}</span>
    `;
    const cb = row.querySelector('input') as HTMLInputElement;
    cb.addEventListener('change', () => {
      if (cb.checked) enabledFiles.add(f.vFile);
      else enabledFiles.delete(f.vFile);
      const c = allFiles.filter((x) => enabledFiles.has(x.vFile)).length;
      $('files-count').textContent = `(${c}/${total})`;
      applyVisibilityIncremental();
    });
    pop.appendChild(row);
  }
}

function setupFocusControls() {
  $('clear-focus-btn').addEventListener('click', () => clearFocus());
  const dir = $('focus-direction') as HTMLSelectElement;
  dir.value = focusDirection;
  dir.addEventListener('change', () => {
    focusDirection = dir.value as FocusDirection;
    applyVisibilityIncremental();
  });
}

function setupFilesPopover() {
  const btn = $('files-btn');
  const pop = $('files-popover');
  btn.addEventListener('click', (ev) => {
    ev.stopPropagation();
    pop.classList.toggle('hidden');
  });
  document.addEventListener('click', (ev) => {
    if (!(ev.target instanceof Node)) return;
    if (!pop.contains(ev.target) && ev.target !== btn) {
      pop.classList.add('hidden');
    }
  });
}

function kindsPresent(): GraphNode['kind'][] {
  const present = new Set<GraphNode['kind']>();
  for (const n of allData.nodes) present.add(n.kind);
  return ALL_KINDS.filter((k) => present.has(k));
}

const SHORT_KIND: Record<GraphNode['kind'], string> = {
  definition: 'Def',
  lemma: 'Thm',
  inductive: 'Ind',
  structure: 'Struct',
  instance: 'Inst',
  constructor: 'Ctor',
  abbreviation: 'Abbrev',
  example: 'Ex',
  external: 'Ext',
  other: 'Other',
};

const KIND_LONG: Record<GraphNode['kind'], string> = {
  definition: 'Definitions',
  lemma: 'Theorems / Lemmas',
  inductive: 'Inductives',
  structure: 'Structures / Classes',
  instance: 'Instances',
  constructor: 'Constructors / Fields',
  abbreviation: 'Abbreviations',
  example: 'Examples',
  external: 'Imported (external)',
  other: 'Other',
};

function renderKindsPopover() {
  const pop = $('kinds-popover');
  pop.innerHTML = '';
  const present = kindsPresent();
  if (present.length === 0) {
    pop.innerHTML = `<div class="file-row muted">No nodes loaded.</div>`;
    updateKindsCount();
    return;
  }
  const header = document.createElement('div');
  header.className = 'file-row file-header';
  header.innerHTML = `
    <span style="flex:1;font-size:11px;">Show node kinds</span>
    <button class="link-btn" data-action="all">All</button>
    <button class="link-btn" data-action="none">None</button>
  `;
  header.querySelector('[data-action="all"]')?.addEventListener('click', () => {
    hiddenNodeKinds.clear();
    renderKindsPopover();
    applyVisibilityIncremental();
  });
  header.querySelector('[data-action="none"]')?.addEventListener('click', () => {
    for (const k of present) hiddenNodeKinds.add(k);
    renderKindsPopover();
    applyVisibilityIncremental();
  });
  pop.appendChild(header);

  for (const k of present) {
    const row = document.createElement('label');
    row.className = 'file-row';
    const checked = !hiddenNodeKinds.has(k);
    row.innerHTML = `
      <input type="checkbox" ${checked ? 'checked' : ''} />
      <span class="kind-chip" style="background:${KIND_COLORS[k]};margin-right:4px;">${SHORT_KIND[k]}</span>
      <span class="file-name">${KIND_LONG[k]}</span>
    `;
    const cb = row.querySelector('input') as HTMLInputElement;
    cb.addEventListener('change', () => {
      if (cb.checked) hiddenNodeKinds.delete(k);
      else hiddenNodeKinds.add(k);
      updateKindsCount();
      applyVisibilityIncremental();
    });
    pop.appendChild(row);
  }
  updateKindsCount();
}

function updateKindsCount() {
  const n = hiddenNodeKinds.size;
  $('kinds-count').textContent = n > 0 ? `(${n} hidden)` : '';
}

function captureSnapshot(): Snapshot {
  const positions: Record<string, { x: number; y: number }> = {};
  cy?.nodes().forEach((n) => {
    const p = n.position();
    positions[n.id()] = { x: p.x, y: p.y };
  });
  return {
    createdAt: Date.now(),
    positions,
    focusSet: [...focusSet],
    focusDirection,
    enabledFiles: [...enabledFiles],
    hiddenNodeKinds: [...hiddenNodeKinds],
    edgeKindDisallowed: [...edgeKindDisallowed],
    hiddenRefTypes: [...hiddenRefTypes],
    layout: currentLayout,
    spacingFactor,
    snapToGrid,
  };
}

function applySnapshot(snap: Snapshot) {
  if (!cy) return;
  // Filter state — replace contents in-place so existing references stay valid.
  focusSet.clear();
  for (const id of snap.focusSet) focusSet.add(id);
  focusDirection = snap.focusDirection;
  enabledFiles = new Set(snap.enabledFiles);
  hiddenNodeKinds.clear();
  for (const k of snap.hiddenNodeKinds) hiddenNodeKinds.add(k as GraphNode['kind']);
  edgeKindDisallowed.clear();
  for (const k of snap.edgeKindDisallowed) edgeKindDisallowed.add(k);
  hiddenRefTypes.clear();
  // Snapshots predating ref-type filtering have no such field.
  for (const t of snap.hiddenRefTypes ?? []) hiddenRefTypes.add(t as RefType);
  // Both filters feed adjacency, which drives focus expansion.
  rebuildAdjacency();
  currentLayout = snap.layout;
  spacingFactor = snap.spacingFactor;
  snapToGrid = snap.snapToGrid;

  // Reflect into UI controls.
  ($('focus-direction') as HTMLSelectElement).value = focusDirection;
  const sp = $('spacing') as HTMLInputElement;
  sp.value = String(spacingFactor);
  $('spacing-val').textContent = spacingFactor.toFixed(2);
  ($('snap-grid') as HTMLInputElement).checked = snapToGrid;

  renderFilesPopover();
  renderKindsPopover();
  renderEdgesPopover();

  // Apply visibility and then positions (visibility might change which cards
  // need positioning).
  applyVisibilityIncremental();

  cy.batch(() => {
    Object.entries(snap.positions).forEach(([id, pos]) => {
      const n = cy!.getElementById(id);
      if (n.length > 0) n.position(pos);
    });
  });
  fitVisibleWithZoomCap();
  syncOverlay();
}

function renderSnapshotsPopover() {
  const pop = $('snapshots-popover');
  pop.innerHTML = '';

  const entries = Object.entries(allSnapshots).sort((a, b) =>
    a[0].localeCompare(b[0]),
  );

  if (entries.length === 0) {
    const empty = document.createElement('div');
    empty.className = 'file-row muted';
    empty.textContent = 'No saved snapshots yet.';
    pop.appendChild(empty);
  }

  for (const [name, snap] of entries) {
    const row = document.createElement('div');
    row.className = 'file-row';
    const date = new Date(snap.createdAt);
    row.innerHTML = `
      <span class="file-name" title="Layout: ${escapeHtml(snap.layout)}">${escapeHtml(name)}</span>
      <span class="file-meta">${escapeHtml(date.toLocaleString())}</span>
      <button class="link-btn" data-act="load">Load</button>
      <button class="link-btn" data-act="del" title="Delete">×</button>
    `;
    row.querySelector('[data-act="load"]')?.addEventListener('click', () => {
      applySnapshot(snap);
      $('snapshots-popover').classList.add('hidden');
    });
    row.querySelector('[data-act="del"]')?.addEventListener('click', () => {
      vscode.postMessage({ type: 'deleteSnapshot', name });
    });
    pop.appendChild(row);
  }

  // Save-current row
  const saveRow = document.createElement('div');
  saveRow.className = 'file-row file-header';
  saveRow.innerHTML = `
    <input type="text" class="snapshot-name" placeholder="Name new snapshot..." style="flex:1;font-size:11px;padding:2px 4px;" />
    <button class="link-btn" data-act="save">Save</button>
  `;
  const inp = saveRow.querySelector('input') as HTMLInputElement;
  const doSave = () => {
    const name = inp.value.trim();
    if (!name) return;
    vscode.postMessage({
      type: 'saveSnapshot',
      name,
      snapshot: captureSnapshot(),
    });
    inp.value = '';
  };
  saveRow.querySelector('[data-act="save"]')?.addEventListener('click', doSave);
  inp.addEventListener('keydown', (ev) => {
    if (ev.key === 'Enter') {
      ev.preventDefault();
      doSave();
    }
  });
  pop.appendChild(saveRow);
}

function setupScreenshotMode() {
  const btn = $('screenshot-btn') as HTMLButtonElement;
  const update = () => {
    const on = document.body.classList.contains('screenshot-mode');
    btn.textContent = on ? 'Exit screenshot' : 'Screenshot mode';
    btn.title = on
      ? 'Restore the toolbar and focus/search highlights'
      : 'Hide UI chrome (focus outlines, search highlights, other toolbar items) for clean screenshots';
  };
  btn.addEventListener('click', () => {
    document.body.classList.toggle('screenshot-mode');
    update();
  });
  update();
}

function setupSnapshotsPopover() {
  const btn = $('snapshots-btn');
  const pop = $('snapshots-popover');
  btn.addEventListener('click', (ev) => {
    ev.stopPropagation();
    pop.classList.toggle('hidden');
    // Refresh from host whenever we open it.
    if (!pop.classList.contains('hidden')) {
      vscode.postMessage({ type: 'listSnapshots' });
    }
  });
  document.addEventListener('click', (ev) => {
    if (!(ev.target instanceof Node)) return;
    if (!pop.contains(ev.target) && ev.target !== btn) {
      pop.classList.add('hidden');
    }
  });
}

function setupKindsPopover() {
  const btn = $('kinds-btn');
  const pop = $('kinds-popover');
  btn.addEventListener('click', (ev) => {
    ev.stopPropagation();
    pop.classList.toggle('hidden');
  });
  document.addEventListener('click', (ev) => {
    if (!(ev.target instanceof Node)) return;
    if (!pop.contains(ev.target) && ev.target !== btn) {
      pop.classList.add('hidden');
    }
  });
}

function renderEdgesPopover() {
  const pop = $('edges-popover');
  pop.innerHTML = '';
  const kinds = kindsPresent();

  if (kinds.length === 0) {
    pop.innerHTML = `<div class="file-row muted">No nodes loaded.</div>`;
    updateEdgeFilterCount();
    return;
  }

  // Reference-type toggles. These filter by *how* a dependency is used,
  // which is orthogonal to the source/target kind matrix below.
  const refHeader = document.createElement('div');
  refHeader.className = 'file-row file-header';
  refHeader.innerHTML =
    `<span style="flex:1;font-size:11px;color:var(--vscode-descriptionForeground);">Reference type</span>`;
  pop.appendChild(refHeader);

  const REF_TYPE_LABEL: Record<RefType, string> = {
    statement: 'Used in statement',
    proof: 'Used in proof only',
  };
  for (const rt of ALL_REF_TYPES) {
    const row = document.createElement('label');
    row.className = 'file-row';
    const cb = document.createElement('input');
    cb.type = 'checkbox';
    cb.checked = !hiddenRefTypes.has(rt);
    cb.addEventListener('change', () => {
      if (cb.checked) hiddenRefTypes.delete(rt);
      else hiddenRefTypes.add(rt);
      // Adjacency drives focus expansion, so it must follow this filter.
      rebuildAdjacency();
      applyVisibilityIncremental();
      updateEdgeFilterCount();
    });
    const swatch = document.createElement('span');
    const c = isDarkTheme() ? REF_TYPE_COLORS[rt].dark : REF_TYPE_COLORS[rt].light;
    swatch.style.cssText =
      `display:inline-block;width:22px;height:0;border-top:2px ${
        rt === 'statement' ? 'solid' : 'dashed'
      } ${c};margin:0 6px;vertical-align:middle;`;
    row.appendChild(cb);
    row.appendChild(swatch);
    row.appendChild(document.createTextNode(REF_TYPE_LABEL[rt]));
    pop.appendChild(row);
  }

  // Transitive reduction toggle.
  const trRow = document.createElement('label');
  trRow.className = 'file-row';
  trRow.title =
    'Hide edges implied by a longer path: if A→B and B→C exist, drop the shortcut A→C. Makes the hierarchy read as clean layers.';
  const trCb = document.createElement('input');
  trCb.type = 'checkbox';
  trCb.checked = hideTransitiveEdges;
  trCb.addEventListener('change', () => {
    hideTransitiveEdges = trCb.checked;
    rebuildAdjacency();
    applyVisibilityIncremental();
    updateEdgeFilterCount();
    // Levels depend on the edge set, so the layout must be recomputed.
    if (currentLayout === 'hierarchy') applyLayout('hierarchy');
  });
  trRow.appendChild(trCb);
  trRow.appendChild(document.createTextNode(' Hide transitive (skip) edges'));
  pop.appendChild(trRow);

  const header = document.createElement('div');
  header.className = 'file-row file-header';
  header.innerHTML = `
    <span style="flex:1;font-size:11px;color:var(--vscode-descriptionForeground);">Source ↓ &nbsp;/&nbsp; Target →</span>
    <button class="link-btn" data-action="all">All</button>
    <button class="link-btn" data-action="none">None</button>
  `;
  header.querySelector('[data-action="all"]')?.addEventListener('click', () => {
    edgeKindDisallowed.clear();
    rebuildAdjacency();
    renderEdgesPopover();
    applyVisibilityIncremental();
  });
  header.querySelector('[data-action="none"]')?.addEventListener('click', () => {
    for (const s of kinds) for (const t of kinds) edgeKindDisallowed.add(`${s}|${t}`);
    rebuildAdjacency();
    renderEdgesPopover();
    applyVisibilityIncremental();
  });
  pop.appendChild(header);

  const table = document.createElement('table');
  table.className = 'kind-matrix';

  const thead = document.createElement('thead');
  const trh = document.createElement('tr');
  trh.appendChild(document.createElement('th'));
  for (const k of kinds) {
    const th = document.createElement('th');
    th.textContent = SHORT_KIND[k];
    trh.appendChild(th);
  }
  thead.appendChild(trh);
  table.appendChild(thead);

  const tbody = document.createElement('tbody');
  for (const src of kinds) {
    const tr = document.createElement('tr');
    const th = document.createElement('th');
    th.textContent = SHORT_KIND[src];
    tr.appendChild(th);
    for (const tgt of kinds) {
      const td = document.createElement('td');
      const cb = document.createElement('input');
      cb.type = 'checkbox';
      const key = `${src}|${tgt}`;
      cb.checked = !edgeKindDisallowed.has(key);
      cb.title = `${src} → ${tgt}`;
      cb.addEventListener('change', () => {
        if (cb.checked) edgeKindDisallowed.delete(key);
        else edgeKindDisallowed.add(key);
        // Focus expansion follows the visible edge set.
        rebuildAdjacency();
        updateEdgeFilterCount();
        applyVisibilityIncremental();
      });
      td.appendChild(cb);
      tr.appendChild(td);
    }
    tbody.appendChild(tr);
  }
  table.appendChild(tbody);
  pop.appendChild(table);
  updateEdgeFilterCount();
}

function updateEdgeFilterCount() {
  const n = edgeKindDisallowed.size + hiddenRefTypes.size;
  $('edges-count').textContent = n > 0 ? `(${n} hidden)` : '';
}

function setupEdgesPopover() {
  const btn = $('edges-btn');
  const pop = $('edges-popover');
  btn.addEventListener('click', (ev) => {
    ev.stopPropagation();
    pop.classList.toggle('hidden');
  });
  document.addEventListener('click', (ev) => {
    if (!(ev.target instanceof Node)) return;
    if (!pop.contains(ev.target) && ev.target !== btn) {
      pop.classList.add('hidden');
    }
  });
}

setupSearch();
setupLayoutSelect();
setupFilesPopover();
setupKindsPopover();
setupEdgesPopover();
setupFocusControls();
setupSnapshotsPopover();
setupScreenshotMode();
// Pull snapshots once at startup.
vscode.postMessage({ type: 'listSnapshots' });
