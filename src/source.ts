// Source-level analysis of Lean declarations.
//
// `.ilean` gives us each declaration's range and identifier, but not its
// *kind* (theorem vs. def vs. structure) and not the boundary between a
// theorem's statement and its proof. Both are recovered here by reading the
// source text within the declaration's known range.
//
// Working inside a known range matters: it means we never scan the whole file
// and never have to guess where a declaration begins or ends, which is the
// bulk of what the Coq port's equivalent module had to do.

import type { NodeKind } from './graphModel.js';
import type { Position, Range } from './ileanParser.js';

/** Leading keyword → node kind. */
const KIND_BY_KEYWORD: Record<string, NodeKind> = {
  theorem: 'lemma',
  lemma: 'lemma',
  example: 'example',
  def: 'definition',
  noncomputable: 'definition',
  abbrev: 'abbreviation',
  inductive: 'inductive',
  structure: 'structure',
  class: 'structure',
  instance: 'instance',
  opaque: 'definition',
  axiom: 'definition',
};

/**
 * Modifiers that may precede the real declaration keyword. `@[simp]`
 * attributes are stripped separately since they can span multiple lines.
 */
const MODIFIERS = new Set([
  'private',
  'protected',
  'partial',
  'unsafe',
  'noncomputable',
  'scoped',
  'local',
  'nonrec',
  '@[simp]',
]);

/** Split a document into lines once, for repeated positional access. */
export function splitLines(text: string): string[] {
  return text.split('\n');
}

/**
 * Remove `@[...]` attribute clusters and `--` line comments from a snippet.
 * Block comments `/- -/` are handled by the scanner, not here.
 */
function stripAttributesAndLineComments(s: string): string {
  let out = '';
  let depth = 0;
  for (let i = 0; i < s.length; i++) {
    if (s.startsWith('@[', i)) {
      depth++;
      i++;
      continue;
    }
    if (depth > 0) {
      if (s[i] === '[') depth++;
      else if (s[i] === ']') depth--;
      continue;
    }
    if (s.startsWith('--', i)) break;
    out += s[i];
  }
  return out;
}

/**
 * Determine a declaration's kind from the source text at its range start.
 * Returns 'other' when no keyword is recognizable.
 *
 * Note that a declaration's `.ilean` range *starts at its doc comment*, not at
 * its keyword — `/-- ... -/` and `@[attr]` both precede the keyword and must
 * be skipped before the first real token is examined.
 */
export function kindAtRange(lines: string[], range: Range, name?: string): NodeKind {
  // Anonymous `example`s are recorded as `_example` and have no source
  // identifier to key off, so the name settles it directly.
  if (name === '_example' || name?.endsWith('._example')) return 'example';
  for (const word of leadingTokens(lines, range, 8)) {
    const kind = KIND_BY_KEYWORD[word];
    // `noncomputable def` — keep scanning past pure modifiers so the more
    // specific keyword wins.
    if (kind && !(MODIFIERS.has(word) && word !== 'instance')) return kind;
    if (!MODIFIERS.has(word) && !kind) return 'other';
  }
  return 'other';
}

/**
 * Yield whitespace-separated tokens from the start of a declaration, skipping
 * doc/block comments, line comments and attribute clusters. Scans at most
 * `maxLines` lines into the range.
 */
function* leadingTokens(lines: string[], range: Range, maxLines: number): Generator<string> {
  const lastLine = Math.min(range.end.line, range.start.line + maxLines);
  let commentDepth = 0;

  for (let ln = range.start.line; ln <= lastLine && ln < lines.length; ln++) {
    const raw = ln === range.start.line ? lines[ln].slice(range.start.column) : lines[ln];

    // Strip block comments, which may span lines (`/-- doc -/`, `/- ... -/`).
    let cleaned = '';
    for (let i = 0; i < raw.length; i++) {
      if (raw.startsWith('/-', i)) { commentDepth++; i++; continue; }
      if (raw.startsWith('-/', i)) { if (commentDepth > 0) commentDepth--; i++; continue; }
      if (commentDepth === 0) cleaned += raw[i];
    }
    if (commentDepth > 0 && !cleaned.trim()) continue;

    cleaned = stripAttributesAndLineComments(cleaned).trim();
    if (!cleaned) continue;
    for (const word of cleaned.split(/\s+/)) yield word;
  }
}

/**
 * Find the position at which a declaration's statement ends and its body or
 * proof begins: the first top-level `:=`, `by` or `where` inside the
 * declaration.
 *
 * "Top-level" means not nested inside brackets and not inside a comment or
 * string. This is what keeps `theorem f (h : p := q)` and `⟨a, b⟩` from
 * producing a false boundary.
 *
 * `where` matters because Lean lets a declaration open its body without any
 * `:=` at all (`def sameCoset : Setoid T where r g1 g2 := ...`); without it
 * the scan would run past the signature and mis-attribute body references to
 * the statement.
 *
 * Returns null when there is no such token — e.g. a `def` written with
 * pattern-matching alternatives (`def add : T → T | m, .zero => m`), or an
 * `inductive`. Callers treat null as "no proof body", so every reference
 * counts as statement.
 */
export function findStatementEnd(lines: string[], range: Range): Position | null {
  let depth = 0;
  let inBlockComment = 0;
  let inString = false;

  for (let ln = range.start.line; ln <= range.end.line && ln < lines.length; ln++) {
    const line = lines[ln];
    const from = ln === range.start.line ? range.start.column : 0;
    const to = ln === range.end.line ? Math.min(range.end.column, line.length) : line.length;

    for (let col = from; col < to; col++) {
      const two = line.slice(col, col + 2);

      if (inBlockComment > 0) {
        if (two === '-/') { inBlockComment--; col++; }
        else if (two === '/-') { inBlockComment++; col++; }
        continue;
      }
      if (inString) {
        if (line[col] === '\\') { col++; continue; }
        if (line[col] === '"') inString = false;
        continue;
      }
      if (two === '/-') { inBlockComment++; col++; continue; }
      if (two === '--') break; // rest of line is a comment
      if (line[col] === '"') { inString = true; continue; }

      if (OPENERS.has(line[col])) { depth++; continue; }
      if (CLOSERS.has(line[col])) { depth--; continue; }

      if (depth !== 0) continue;

      if (two === ':=') return { line: ln, column: col };

      // `by` and `where` must be standalone tokens, not identifier fragments
      // (`byte`, `standby`, `elsewhere`).
      for (const kw of BODY_KEYWORDS) {
        if (
          line.startsWith(kw, col) &&
          !isIdentChar(line[col - 1]) &&
          !isIdentChar(line[col + kw.length])
        ) {
          return { line: ln, column: col };
        }
      }
    }
  }
  return null;
}

/** Tokens that open a declaration body without an explicit `:=`. */
const BODY_KEYWORDS = ['by', 'where'];

const OPENERS = new Set(['(', '[', '{', '⟨', '⦃']);
const CLOSERS = new Set([')', ']', '}', '⟩', '⦄']);

function isIdentChar(ch: string | undefined): boolean {
  if (!ch) return false;
  return /[A-Za-z0-9_'!?.]/.test(ch);
}

/**
 * Extract a one-line signature for display: the declaration text up to (but
 * excluding) its statement end, whitespace-collapsed.
 */
export function extractSignature(lines: string[], range: Range): string {
  const end = findStatementEnd(lines, range) ?? {
    line: Math.min(range.end.line, range.start.line + 3),
    column: Number.MAX_SAFE_INTEGER,
  };
  const parts: string[] = [];
  for (let ln = range.start.line; ln <= end.line && ln < lines.length; ln++) {
    const line = lines[ln];
    const from = ln === range.start.line ? range.start.column : 0;
    const to = ln === end.line ? Math.min(end.column, line.length) : line.length;
    parts.push(line.slice(from, to));
  }
  return parts
    .map((l) => stripAttributesAndLineComments(l))
    .join(' ')
    .replace(/\s+/g, ' ')
    .trim()
    .replace(/[\s:=]+$/, '');
}

/** Slice a declaration's full source text out of the document. */
export function sliceDeclaration(
  lines: string[],
  range: Range,
  opts: { clipToStatement?: boolean } = {},
): { text: string; startLine: number } {
  let endLine = range.end.line;
  let endCol = range.end.column;
  if (opts.clipToStatement) {
    const end = findStatementEnd(lines, range);
    if (end) {
      endLine = end.line;
      endCol = end.column;
    }
  }
  const parts: string[] = [];
  for (let ln = range.start.line; ln <= endLine && ln < lines.length; ln++) {
    const line = lines[ln];
    const from = ln === range.start.line ? range.start.column : 0;
    const to = ln === endLine ? Math.min(endCol, line.length) : line.length;
    parts.push(line.slice(from, to));
  }
  return {
    text: parts.join('\n').replace(/\s+$/, ''),
    // .ilean lines are 0-based; editors and the webview want 1-based.
    startLine: range.start.line + 1,
  };
}
