import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import * as path from 'node:path';
import { parseIlean } from '../ileanParser.js';
import { buildGraph, isInternalName, shortName, type FocusFileIlean, type NodeKind } from '../graphModel.js';
import { kindAtRange, splitLines, findStatementEnd } from '../source.js';

const fixtures = path.join(__dirname, 'fixtures');

function loadFixture(): { focus: FocusFileIlean[]; kinds: Map<string, NodeKind>; lines: string[] } {
  const ilean = parseIlean(readFileSync(path.join(fixtures, 'Basic.ilean'), 'utf8'));
  const lines = splitLines(readFileSync(path.join(fixtures, 'Basic.lean'), 'utf8'));
  const kinds = new Map<string, NodeKind>();
  for (const d of ilean.decls) kinds.set(d.name, kindAtRange(lines, d.range));
  // Constructors/fields/examples live only in `references`, not `decls`.
  for (const r of ilean.references) {
    if (r.module === ilean.module && r.definition && !kinds.has(r.name)) {
      kinds.set(r.name, kindAtRange(lines, r.definition.range));
    }
  }
  return {
    focus: [{ leanFile: '/x/Basic.lean', ileanFile: '/x/Basic.ilean', ilean }],
    kinds,
    lines,
  };
}

test('shortName takes the last component', () => {
  assert.equal(shortName('Point.add_comm'), 'add_comm');
  assert.equal(shortName('foo'), 'foo');
});

test('isInternalName filters Lean-generated declarations', () => {
  assert.ok(isInternalName('Unary.noConfusion'));
  assert.ok(isInternalName('Point.casesOn'));
  assert.ok(isInternalName('Unary.add.eq_1'));
  assert.ok(!isInternalName('Point.add_comm'));
  assert.ok(!isInternalName('Unary.add'));
});

test('builds nodes for real local declarations only', () => {
  const { focus, kinds } = loadFixture();
  const g = buildGraph(focus, { kinds });
  const ids = new Set(g.nodes.map((n) => n.id));
  assert.ok(ids.has('Unary.add'), 'expected Unary.add');
  assert.ok(ids.has('Point.add_comm'), 'expected Point.add_comm');
  assert.ok(ids.has('Unary'), 'expected the inductive itself');
  // Nothing from Mathlib/core leaks in by default.
  for (const n of g.nodes) {
    assert.ok(!n.external, `unexpected external node ${n.id}`);
    assert.equal(n.module, 'Playground.Basic');
  }
});

test('classifies kinds from source keywords', () => {
  const { focus, kinds } = loadFixture();
  const g = buildGraph(focus, { kinds });
  const kindOf = (id: string) => g.nodes.find((n) => n.id === id)?.kind;
  assert.equal(kindOf('Unary'), 'inductive');
  assert.equal(kindOf('Point'), 'structure');
  assert.equal(kindOf('Unary.add'), 'definition');
  assert.equal(kindOf('Unary.add_zero'), 'lemma');
  assert.equal(kindOf('Point.add_comm'), 'lemma');
});

test('edges follow the recorded enclosing declaration', () => {
  const { focus, kinds } = loadFixture();
  const g = buildGraph(focus, { kinds });
  const has = (s: string, t: string) => g.edges.some((e) => e.source === s && e.target === t);
  // theorem add_comm ... simp [Point.add, ...]  → add_comm depends on add
  assert.ok(has('Point.add_comm', 'Point.add'), 'add_comm → add');
  // instance : Add Point := ⟨add⟩
  assert.ok(has('Point.instAdd', 'Point.add'), 'instAdd → add');
  // Statement mentions the type.
  assert.ok(has('Point.add', 'Point'), 'add → Point');
});

test('self-references never become edges', () => {
  const { focus, kinds } = loadFixture();
  const g = buildGraph(focus, { kinds });
  for (const e of g.edges) assert.notEqual(e.source, e.target);
});

test('constructors are excluded by default and included on request', () => {
  const { focus, kinds } = loadFixture();
  const without = buildGraph(focus, { kinds });
  const withThem = buildGraph(focus, { kinds, includeConstructors: true });
  const idsWithout = new Set(without.nodes.map((n) => n.id));
  const idsWith = new Set(withThem.nodes.map((n) => n.id));

  assert.ok(!idsWithout.has('Unary.zero'), 'constructor should be hidden by default');
  assert.ok(idsWith.has('Unary.zero'), 'constructor should appear when requested');
  assert.ok(idsWith.has('Point.x'), 'structure field should appear when requested');
  // A sibling definition sharing the namespace prefix is NOT a constructor.
  assert.ok(idsWithout.has('Unary.add'), 'Unary.add is a def, not a constructor');
  assert.equal(withThem.nodes.find((n) => n.id === 'Unary.zero')?.kind, 'constructor');
});

test('external deps are dropped by default, added as leaves on request', () => {
  const { focus, kinds } = loadFixture();
  const hidden = buildGraph(focus, { kinds });
  assert.equal(hidden.nodes.filter((n) => n.external).length, 0);

  const shown = buildGraph(focus, { kinds, showExternalDeps: true });
  const ext = shown.nodes.filter((n) => n.external);
  assert.ok(ext.length > 0, 'expected some external nodes');
  const extIds = new Set(ext.map((n) => n.id));
  assert.ok(extIds.has('Int.add_comm'), 'Int.add_comm should appear as external');
  // External nodes are leaves: they never have outgoing edges.
  for (const e of shown.edges) {
    assert.ok(!extIds.has(e.source), `external ${e.source} should not have outgoing edges`);
  }
});

test('statement/proof split attributes proof-only refs correctly', () => {
  const { focus, kinds, lines } = loadFixture();
  const statementEnds = new Map<string, { line: number; column: number }>();
  for (const d of focus[0].ilean!.decls) {
    const end = findStatementEnd(lines, d.range);
    if (end) statementEnds.set(d.name, end);
  }
  const g = buildGraph(focus, { kinds, statementEnds, showExternalDeps: true });

  // `theorem add_comm ... := by show Point.add ...; simp [Point.add, Int.add_comm]`
  // Every mention of Point.add is after the `by`, so it's proof-only.
  const e = g.edges.find((x) => x.source === 'Point.add_comm' && x.target === 'Point.add');
  assert.ok(e, 'expected add_comm → add edge');
  assert.equal(e!.statementCount, 0, 'no statement refs expected');
  assert.ok(e!.proofCount > 0, 'expected proof refs');

  // `def add (p q : Point) : Point := ⟨...⟩` — Point appears in the signature.
  const sig = g.edges.find((x) => x.source === 'Point.add' && x.target === 'Point');
  assert.ok(sig, 'expected add → Point edge');
  assert.ok(sig!.statementCount > 0, 'Point is used in add’s signature');
});

test('a missing .ilean yields an empty graph rather than throwing', () => {
  const g = buildGraph([{ leanFile: '/x/A.lean', ileanFile: '/x/A.ilean', ilean: null }]);
  assert.deepEqual(g.nodes, []);
  assert.deepEqual(g.edges, []);
});
