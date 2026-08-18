import { test } from 'node:test';
import assert from 'node:assert/strict';
import { kindAtRange, findStatementEnd, extractSignature, splitLines, sliceDeclaration } from '../source.js';
import type { Range } from '../ileanParser.js';

function doc(...lines: string[]): string[] {
  return lines;
}

function whole(lines: string[]): Range {
  return {
    start: { line: 0, column: 0 },
    end: { line: lines.length - 1, column: lines[lines.length - 1].length },
  };
}

test('recognizes declaration keywords', () => {
  const cases: Array<[string, string]> = [
    ['theorem foo : True := trivial', 'lemma'],
    ['lemma foo : True := trivial', 'lemma'],
    ['def foo : Nat := 1', 'definition'],
    ['abbrev foo := 1', 'abbreviation'],
    ['inductive Foo where', 'inductive'],
    ['structure Foo where', 'structure'],
    ['class Foo where', 'structure'],
    ['instance : Add Foo := ⟨f⟩', 'instance'],
    ['example : True := trivial', 'example'],
  ];
  for (const [src, expected] of cases) {
    const lines = doc(src);
    assert.equal(kindAtRange(lines, whole(lines)), expected, src);
  }
});

test('sees through attributes and modifiers to the real keyword', () => {
  const a = doc('@[simp] theorem foo : True := trivial');
  assert.equal(kindAtRange(a, whole(a)), 'lemma');
  const b = doc('private def foo : Nat := 1');
  assert.equal(kindAtRange(b, whole(b)), 'definition');
  const c = doc('noncomputable def foo : Nat := 1');
  assert.equal(kindAtRange(c, whole(c)), 'definition');
  const d = doc('@[simp, norm_cast]', 'theorem foo : True := trivial');
  assert.equal(kindAtRange(d, whole(d)), 'lemma');
});

test('finds a top-level := as the statement boundary', () => {
  const lines = doc('theorem foo (n : Nat) : n = n := rfl');
  const end = findStatementEnd(lines, whole(lines));
  assert.deepEqual(end, { line: 0, column: 30 });
});

test('finds a top-level by as the statement boundary', () => {
  const lines = doc('theorem foo (n : Nat) : n = n := by', '  rfl');
  const end = findStatementEnd(lines, whole(lines));
  // The `:=` comes first and is the true boundary.
  assert.deepEqual(end, { line: 0, column: 30 });
});

test('ignores := nested inside brackets (default argument)', () => {
  const lines = doc('theorem foo (h : p := by simp) : q := rfl');
  const end = findStatementEnd(lines, whole(lines));
  assert.ok(end, 'expected a boundary');
  // Must be the := at column 35, not the one inside the parens at 19.
  assert.equal(end!.column, 35);
});

test('ignores := inside anonymous-constructor brackets', () => {
  const lines = doc('def p : Point := ⟨a, b⟩');
  const end = findStatementEnd(lines, whole(lines));
  assert.deepEqual(end, { line: 0, column: 14 });
});

test('does not treat "by" inside an identifier as a boundary', () => {
  const lines = doc('theorem foo (byte : Nat) (standby : Nat) : True := trivial');
  const end = findStatementEnd(lines, whole(lines));
  assert.equal(end!.column, 48, 'should find the := , not "by" in byte/standby');
});

test('ignores := inside comments and strings', () => {
  const a = doc('def foo : String := "x := y"');
  assert.equal(findStatementEnd(a, whole(a))!.column, 17);
  const b = doc('def foo /- x := y -/ : Nat := 1');
  assert.equal(findStatementEnd(b, whole(b))!.column, 27);
  const c = doc('def foo : Nat := 1 -- trailing := comment');
  assert.equal(findStatementEnd(c, whole(c))!.column, 14);
});

test('treats `where` as a body opener when there is no :=', () => {
  // Lean allows a declaration to open its body with `where` and no `:=`.
  const lines = doc('def sameCoset : Setoid T where', '  r g1 g2 := f g1 = f g2');
  const end = findStatementEnd(lines, whole(lines));
  assert.deepEqual(end, { line: 0, column: 25 });
});

test('structure fields are body, not statement', () => {
  const lines = doc('structure Group (T : Type) where', '  op : T -> T -> T');
  const end = findStatementEnd(lines, whole(lines));
  assert.deepEqual(end, { line: 0, column: 27 });
});

test('does not treat "where" inside an identifier as a boundary', () => {
  const lines = doc('def elsewhere (nowhere : Nat) : Nat := 1');
  const end = findStatementEnd(lines, whole(lines));
  assert.equal(end!.column, 36, 'should find the :=, not "where" in elsewhere/nowhere');
});

test('returns null when there is no body separator at all', () => {
  // Pattern-matching alternatives have neither := nor where.
  const b = doc('def add : Unary → Unary → Unary', '  | m, .zero => m');
  assert.equal(findStatementEnd(b, whole(b)), null);
  const c = doc('inductive Foo', '  | a', '  | b');
  assert.equal(findStatementEnd(c, whole(c)), null);
});

test('extractSignature returns the statement without the body', () => {
  const lines = doc('theorem add_comm (p q : Point) :', '    p + q = q + p := by');
  assert.equal(extractSignature(lines, whole(lines)), 'theorem add_comm (p q : Point) : p + q = q + p');
});

test('sliceDeclaration can clip a proof body away', () => {
  const lines = doc('theorem foo : True := by', '  trivial');
  const full = sliceDeclaration(lines, whole(lines));
  assert.ok(full.text.includes('trivial'));
  assert.equal(full.startLine, 1, 'startLine is 1-based for editors');

  const clipped = sliceDeclaration(lines, whole(lines), { clipToStatement: true });
  assert.ok(!clipped.text.includes('trivial'));
  assert.equal(clipped.text, 'theorem foo : True');
});
