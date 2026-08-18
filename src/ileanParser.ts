// Parser for Lean 4 `.ilean` files.
//
// `.ilean` is the JSON sidecar Lean's language server writes alongside `.olean`
// during `lake build`. It exists to power find-references, which makes it an
// almost exact analogue of Coq's `.glob` — but a friendlier one:
//
//   - It's JSON, so no bespoke line grammar.
//   - Positions are (line, column) rather than byte offsets.
//   - Each usage records the *enclosing declaration* by name, so we never have
//     to infer which definition a reference belongs to. (The Coq port had to
//     binary-search a sorted def table and still needed a fallback heuristic.)
//
// Shape (version 5):
//
//   {
//     "module": "Playground.Basic",
//     "version": 5,
//     "directImports": [["Mathlib", false, false, false], ...],
//     "decls": { "<name>": [sl, sc, el, ec, ssl, ssc, sel, sec] },
//     "references": {
//       "<json-encoded ident>": {
//         "definition": [sl, sc, el, ec] | [sl, sc, el, ec, "<parent>"] | null,
//         "usages": [[sl, sc, el, ec] | [sl, sc, el, ec, "<parent>"], ...]
//       }
//     }
//   }
//
// Two details that are easy to get wrong and are load-bearing here:
//
//   1. Reference keys are JSON *strings containing JSON*, e.g.
//      "{\"c\":{\"m\":\"Init.Prelude\",\"n\":\"Nat\"}}". They must be parsed a
//      second time. A `c` key is a global constant (what we want); an `f` key
//      is a local free variable (which we drop).
//
//   2. The trailing parent-declaration element of a usage tuple is OPTIONAL.
//      Empirically ~7% of usages lack it — those are references that don't sit
//      inside any declaration (e.g. in a `variable` binder). They cannot become
//      graph edges and are dropped.

export interface Position {
  /** 0-based, as stored in the .ilean. */
  line: number;
  /** 0-based UTF-16 column. */
  column: number;
}

export interface Range {
  start: Position;
  end: Position;
}

export interface DeclEntry {
  /** Fully-qualified declaration name, e.g. "Point.add_comm". */
  name: string;
  /** Range covering the whole declaration, including its body/proof. */
  range: Range;
  /** Range covering just the identifier being declared. */
  selectionRange: Range;
}

export interface UsageEntry {
  range: Range;
  /**
   * Fully-qualified name of the declaration this usage appears inside, or
   * null when the .ilean did not record one (reference outside any decl).
   */
  parent: string | null;
}

export interface ReferenceEntry {
  /** Module the referenced constant is declared in. */
  module: string;
  /** Fully-qualified name of the referenced constant. */
  name: string;
  /** Where this constant is defined, when it's defined in *this* module. */
  definition: UsageEntry | null;
  usages: UsageEntry[];
}

export interface IleanFile {
  module: string;
  version: number;
  directImports: string[];
  decls: DeclEntry[];
  references: ReferenceEntry[];
}

export class IleanParseError extends Error {}

/** The version we've validated against. Newer files still parse, but warn. */
export const SUPPORTED_ILEAN_VERSION = 5;

function toRange(t: readonly unknown[], what: string): Range {
  if (t.length < 4) {
    throw new IleanParseError(`${what}: expected >=4 position elements, got ${t.length}`);
  }
  const [sl, sc, el, ec] = t;
  if (
    typeof sl !== 'number' ||
    typeof sc !== 'number' ||
    typeof el !== 'number' ||
    typeof ec !== 'number'
  ) {
    throw new IleanParseError(`${what}: non-numeric position element`);
  }
  return { start: { line: sl, column: sc }, end: { line: el, column: ec } };
}

/**
 * Convert a usage/definition tuple. The 5th element, when present, is the
 * enclosing declaration name.
 */
function toUsage(t: readonly unknown[], what: string): UsageEntry {
  const range = toRange(t, what);
  const parent = t.length >= 5 && typeof t[4] === 'string' ? t[4] : null;
  return { range, parent };
}

/**
 * Reference keys are JSON-encoded idents. Returns null for anything that isn't
 * a global constant (`c`), which includes local free variables (`f`).
 */
function parseRefKey(key: string): { module: string; name: string } | null {
  let decoded: unknown;
  try {
    decoded = JSON.parse(key);
  } catch {
    return null;
  }
  if (typeof decoded !== 'object' || decoded === null) return null;
  const c = (decoded as Record<string, unknown>).c;
  if (typeof c !== 'object' || c === null) return null;
  const { m, n } = c as Record<string, unknown>;
  if (typeof m !== 'string' || typeof n !== 'string') return null;
  return { module: m, name: n };
}

export function parseIlean(content: string): IleanFile {
  let raw: unknown;
  try {
    raw = JSON.parse(content);
  } catch (err) {
    throw new IleanParseError(`not valid JSON: ${err}`);
  }
  if (typeof raw !== 'object' || raw === null) {
    throw new IleanParseError('expected a JSON object at the top level');
  }
  const obj = raw as Record<string, unknown>;

  const module = typeof obj.module === 'string' ? obj.module : '';
  if (!module) throw new IleanParseError('missing "module"');
  const version = typeof obj.version === 'number' ? obj.version : 0;

  // directImports entries are [name, runtimeOnly, exported, ...] tuples; we
  // only need the module name.
  const directImports: string[] = [];
  if (Array.isArray(obj.directImports)) {
    for (const imp of obj.directImports) {
      if (typeof imp === 'string') directImports.push(imp);
      else if (Array.isArray(imp) && typeof imp[0] === 'string') directImports.push(imp[0]);
    }
  }

  const decls: DeclEntry[] = [];
  if (typeof obj.decls === 'object' && obj.decls !== null) {
    for (const [name, value] of Object.entries(obj.decls as Record<string, unknown>)) {
      if (!Array.isArray(value) || value.length < 8) continue;
      try {
        decls.push({
          name,
          range: toRange(value.slice(0, 4), `decls[${name}]`),
          selectionRange: toRange(value.slice(4, 8), `decls[${name}].selection`),
        });
      } catch {
        // A malformed entry shouldn't sink the whole file.
        continue;
      }
    }
  }

  const references: ReferenceEntry[] = [];
  if (typeof obj.references === 'object' && obj.references !== null) {
    for (const [key, value] of Object.entries(obj.references as Record<string, unknown>)) {
      const ident = parseRefKey(key);
      if (!ident) continue; // local fvar or unrecognized key shape
      if (typeof value !== 'object' || value === null) continue;
      const v = value as Record<string, unknown>;

      let definition: UsageEntry | null = null;
      if (Array.isArray(v.definition)) {
        try {
          definition = toUsage(v.definition, `references[${ident.name}].definition`);
        } catch {
          definition = null;
        }
      }

      const usages: UsageEntry[] = [];
      if (Array.isArray(v.usages)) {
        for (const u of v.usages) {
          if (!Array.isArray(u)) continue;
          try {
            usages.push(toUsage(u, `references[${ident.name}].usages`));
          } catch {
            continue;
          }
        }
      }

      references.push({ module: ident.module, name: ident.name, definition, usages });
    }
  }

  return { module, version, directImports, decls, references };
}

/**
 * Map a module name to its `.ilean` path within a Lake build directory.
 * "Playground.Basic" → "<buildDir>/Playground/Basic.ilean"
 */
export function ileanPathForModule(buildLibDir: string, module: string, sep = '/'): string {
  return `${buildLibDir}${sep}${module.split('.').join(sep)}.ilean`;
}
