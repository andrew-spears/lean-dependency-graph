// Build a filtered dependency graph from parsed .ilean files.
//
// Inputs: per-focus-module parsed .ilean results plus the absolute path to the
// corresponding .lean source.
//
// Output:
//   - Nodes: one per declaration in any focus module, keyed by its
//     fully-qualified name (which is already globally unique in Lean, so
//     unlike the Coq port there's no `module:ident` composite key).
//   - Edges: one per (sourceDecl, targetDecl) pair, read directly off each
//     usage's recorded parent declaration.
//
// Compared to the Coq version this is substantially simpler: `.ilean` records
// the enclosing declaration of every usage, so there is no containing-def
// inference, no byte-offset binary search, and no disambiguator stripping.

import type { IleanFile, Position, Range, UsageEntry } from './ileanParser.js';

export type NodeKind =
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

export interface GraphNode {
  id: string;             // fully-qualified name
  module: string;
  ident: string;          // last component, for display
  kind: NodeKind;
  leanFile: string;       // absolute path to the .lean file ('' for external)
  range: Range;
  selectionRange: Range;
  /** True when this node is an imported declaration, not one we own. */
  external: boolean;
}

export interface GraphEdge {
  id: string;             // `${sourceId}->${targetId}`
  source: string;
  target: string;
  count: number;             // total references
  statementCount: number;    // refs occurring in the source's statement
  proofCount: number;        // refs occurring in the source's proof body
}

export interface GraphData {
  nodes: GraphNode[];
  edges: GraphEdge[];
}

export interface FocusFileIlean {
  /** Absolute path to the .lean file. */
  leanFile: string;
  /** Absolute path to the corresponding .ilean file. */
  ileanFile: string;
  /** Parsed .ilean (or null if missing/unparseable). */
  ilean: IleanFile | null;
}

export interface BuildOptions {
  /** When false, drop inductive constructors and structure fields. */
  includeConstructors?: boolean;
  /**
   * When true, imported declarations (Mathlib, core) become leaf nodes with no
   * outgoing edges. When false they're dropped entirely, as in the Coq port.
   */
  showExternalDeps?: boolean;
  /** Declaration name → syntactic kind, derived from the source text. */
  kinds?: Map<string, NodeKind>;
  /**
   * Declaration name → position at which its statement ends and its
   * body/proof begins (the top-level `:=` or `by`). Used to classify each
   * reference as in-statement vs. in-proof. Absent ⇒ everything counts as
   * statement.
   */
  statementEnds?: Map<string, Position>;
}

/** Order two positions. Negative when `a` precedes `b`. */
function comparePos(a: Position, b: Position): number {
  if (a.line !== b.line) return a.line - b.line;
  return a.column - b.column;
}

/** Last dot-separated component, e.g. "Point.add_comm" → "add_comm". */
export function shortName(name: string): string {
  const i = name.lastIndexOf('.');
  return i < 0 ? name : name.slice(i + 1);
}

/**
 * Lean emits auto-generated declarations alongside user ones (`.proof_1`,
 * `.eq_def`, match arms, instance internals). They're noise in a dependency
 * graph, so they never become nodes.
 */
export function isInternalName(name: string): boolean {
  return (
    name.includes('._') ||
    /\._(proof|eq|match|sizeOf|unsafe)/.test(name) ||
    /\.(proof|eq|match)_\d+$/.test(name) ||
    name.startsWith('_private.') ||
    name.includes('.inj') && /\.inj(Eq|Arrow)?$/.test(name) ||
    /\.(noConfusion|noConfusionType|casesOn|recOn|brecOn|below|ibelow|ndrec|ndrecOn|rec)$/.test(name) ||
    /\.(toCtorIdx|ofNat|ctorIdx)$/.test(name)
  );
}

/**
 * A declaration is a constructor/field of another when some other declaration
 * in the same module is a strict name prefix of it. `Point.x` is a field of
 * `Point`; `Unary.succ` is a constructor of `Unary`.
 *
 * This is a heuristic — `Point.add` is also prefixed by `Point` but is a
 * genuine top-level definition. We therefore only treat a decl as a
 * constructor when its parent is an inductive/structure AND the decl's own
 * range is nested inside the parent's range (constructors are declared inside
 * the `inductive`/`structure` block; sibling definitions are not).
 */
function isConstructorOf(
  declRange: Range,
  parentRange: Range,
): boolean {
  return (
    comparePos(parentRange.start, declRange.start) <= 0 &&
    comparePos(declRange.end, parentRange.end) <= 0
  );
}

export function buildGraph(
  focusIleans: FocusFileIlean[],
  opts: BuildOptions = {},
): GraphData {
  const includeConstructors = opts.includeConstructors ?? false;
  const showExternalDeps = opts.showExternalDeps ?? false;
  const kinds = opts.kinds ?? new Map<string, NodeKind>();

  const nodes = new Map<string, GraphNode>();
  const focusModules = new Set<string>();
  /** Declaration name → its owning focus file, for statement/proof lookup. */
  const declRanges = new Map<string, Range>();

  // Pass 1: every declaration in a focus module becomes a candidate node.
  //
  // Nodes come from two places, and both are needed:
  //
  //   - `decls` holds top-level declarations, with a full range covering the
  //     body and a selection range covering the identifier.
  //   - `references` holds constructors and structure fields (`Unary.zero`,
  //     `Point.x`), which do NOT appear in `decls` at all — they're only
  //     visible as locally-defined references. Anonymous `example`s likewise.
  //
  // For the latter we only have the identifier's range, so full range and
  // selection range coincide.
  for (const f of focusIleans) {
    if (!f.ilean) continue;
    const module = f.ilean.module;
    focusModules.add(module);

    for (const d of f.ilean.decls) {
      if (isInternalName(d.name)) continue;
      declRanges.set(d.name, d.range);
      if (nodes.has(d.name)) continue;
      nodes.set(d.name, {
        id: d.name,
        module,
        ident: shortName(d.name),
        kind: kinds.get(d.name) ?? 'other',
        leanFile: f.leanFile,
        range: d.range,
        selectionRange: d.selectionRange,
        external: false,
      });
    }

    for (const ref of f.ilean.references) {
      if (ref.module !== module) continue;   // defined elsewhere
      if (!ref.definition) continue;         // not defined in this file
      if (isInternalName(ref.name)) continue;
      if (nodes.has(ref.name)) continue;     // already covered by `decls`
      nodes.set(ref.name, {
        id: ref.name,
        module,
        ident: shortName(ref.name),
        kind: kinds.get(ref.name) ?? 'other',
        leanFile: f.leanFile,
        range: ref.definition.range,
        selectionRange: ref.definition.range,
        external: false,
      });
    }
  }

  // Pass 2: classify constructors/fields, and drop them unless requested.
  // A decl is a constructor when another *kept* decl in the same module both
  // name-prefixes it and encloses it positionally.
  const byModule = new Map<string, GraphNode[]>();
  for (const n of nodes.values()) {
    const list = byModule.get(n.module);
    if (list) list.push(n);
    else byModule.set(n.module, [n]);
  }
  for (const [, siblings] of byModule) {
    for (const n of siblings) {
      const dot = n.id.lastIndexOf('.');
      if (dot < 0) continue;
      const parentName = n.id.slice(0, dot);
      const parent = nodes.get(parentName);
      if (!parent) continue;
      if (parent.kind !== 'inductive' && parent.kind !== 'structure') continue;
      if (isConstructorOf(n.range, parent.range)) {
        n.kind = 'constructor';
      }
    }
  }
  if (!includeConstructors) {
    for (const [id, n] of [...nodes]) {
      if (n.kind === 'constructor') nodes.delete(id);
    }
  }

  // Pass 3: walk references. Each usage names its enclosing declaration, so an
  // edge is a direct read rather than an inference.
  const edgeMap = new Map<string, GraphEdge>();

  for (const f of focusIleans) {
    if (!f.ilean) continue;

    for (const ref of f.ilean.references) {
      if (isInternalName(ref.name)) continue;
      const targetIsLocal = focusModules.has(ref.module);

      // Decide whether the target is representable as a node.
      let targetId: string | null = null;
      if (targetIsLocal) {
        if (nodes.has(ref.name)) targetId = ref.name;
      } else if (showExternalDeps) {
        targetId = ref.name;
        if (!nodes.has(targetId)) {
          nodes.set(targetId, {
            id: targetId,
            module: ref.module,
            ident: shortName(ref.name),
            kind: 'external',
            leanFile: '',
            range: ref.definition?.range ?? ZERO_RANGE,
            selectionRange: ref.definition?.range ?? ZERO_RANGE,
            external: true,
          });
        }
      }
      if (!targetId) continue;

      for (const usage of ref.usages) {
        const sourceId = usage.parent;
        if (!sourceId) continue;          // usage outside any declaration
        if (!nodes.has(sourceId)) continue; // e.g. a dropped constructor
        if (sourceId === targetId) continue; // recursion — not an edge

        const inStatement = classifyUsage(sourceId, usage, opts.statementEnds);
        const edgeId = `${sourceId}->${targetId}`;
        const existing = edgeMap.get(edgeId);
        if (existing) {
          existing.count += 1;
          if (inStatement) existing.statementCount += 1;
          else existing.proofCount += 1;
        } else {
          edgeMap.set(edgeId, {
            id: edgeId,
            source: sourceId,
            target: targetId,
            count: 1,
            statementCount: inStatement ? 1 : 0,
            proofCount: inStatement ? 0 : 1,
          });
        }
      }
    }
  }

  // External nodes that ended up with no edges are noise; drop them.
  if (showExternalDeps) {
    const referenced = new Set<string>();
    for (const e of edgeMap.values()) referenced.add(e.target);
    for (const [id, n] of [...nodes]) {
      if (n.external && !referenced.has(id)) nodes.delete(id);
    }
  }

  return { nodes: [...nodes.values()], edges: [...edgeMap.values()] };
}

const ZERO_RANGE: Range = {
  start: { line: 0, column: 0 },
  end: { line: 0, column: 0 },
};

/**
 * A usage is "in the statement" when it precedes the declaration's
 * statement-end position. With no recorded boundary we default to statement,
 * matching the Coq port's behavior for non-lemma sources.
 */
function classifyUsage(
  sourceId: string,
  usage: UsageEntry,
  statementEnds?: Map<string, Position>,
): boolean {
  const end = statementEnds?.get(sourceId);
  if (!end) return true;
  return comparePos(usage.range.start, end) < 0;
}

export const _internal = { comparePos, isConstructorOf, classifyUsage };
