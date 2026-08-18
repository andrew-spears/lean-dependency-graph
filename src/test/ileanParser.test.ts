import { test } from 'node:test';
import assert from 'node:assert/strict';
import { parseIlean, IleanParseError, ileanPathForModule } from '../ileanParser.js';

const MINIMAL = JSON.stringify({
  module: 'A.B',
  version: 5,
  directImports: [['Mathlib', false, false, false]],
  decls: {
    'A.B.foo': [10, 0, 12, 5, 10, 4, 10, 7],
  },
  references: {
    '{"c":{"m":"A.B","n":"A.B.foo"}}': {
      definition: [10, 4, 10, 7],
      usages: [[20, 2, 20, 5, 'A.B.bar']],
    },
  },
});

test('parses module, version and imports', () => {
  const f = parseIlean(MINIMAL);
  assert.equal(f.module, 'A.B');
  assert.equal(f.version, 5);
  assert.deepEqual(f.directImports, ['Mathlib']);
});

test('parses decl range and selection range separately', () => {
  const f = parseIlean(MINIMAL);
  assert.equal(f.decls.length, 1);
  const d = f.decls[0];
  assert.equal(d.name, 'A.B.foo');
  assert.deepEqual(d.range, { start: { line: 10, column: 0 }, end: { line: 12, column: 5 } });
  assert.deepEqual(d.selectionRange, {
    start: { line: 10, column: 4 },
    end: { line: 10, column: 7 },
  });
});

test('double-decodes the JSON-in-JSON reference key', () => {
  const f = parseIlean(MINIMAL);
  assert.equal(f.references.length, 1);
  assert.equal(f.references[0].module, 'A.B');
  assert.equal(f.references[0].name, 'A.B.foo');
});

test('captures the enclosing declaration of a usage', () => {
  const f = parseIlean(MINIMAL);
  assert.equal(f.references[0].usages[0].parent, 'A.B.bar');
});

test('4-element usage tuples yield a null parent rather than throwing', () => {
  const src = JSON.stringify({
    module: 'M',
    version: 5,
    decls: {},
    references: {
      '{"c":{"m":"Init.Prelude","n":"Nat"}}': {
        definition: null,
        usages: [
          [1, 2, 1, 3],
          [4, 5, 4, 6, 'M.thing'],
        ],
      },
    },
  });
  const f = parseIlean(src);
  const u = f.references[0].usages;
  assert.equal(u.length, 2);
  assert.equal(u[0].parent, null);
  assert.equal(u[1].parent, 'M.thing');
});

test('drops local free-variable (f-keyed) references', () => {
  const src = JSON.stringify({
    module: 'M',
    version: 5,
    decls: {},
    references: {
      '{"f":{"id":"_uniq.1"}}': { definition: null, usages: [[1, 1, 1, 2, 'M.x']] },
      '{"c":{"m":"M","n":"M.keep"}}': { definition: null, usages: [] },
    },
  });
  const f = parseIlean(src);
  assert.equal(f.references.length, 1);
  assert.equal(f.references[0].name, 'M.keep');
});

test('rejects non-JSON and objects without a module', () => {
  assert.throws(() => parseIlean('not json'), IleanParseError);
  assert.throws(() => parseIlean('{"version":5}'), IleanParseError);
});

test('a malformed decl entry does not sink the whole file', () => {
  const src = JSON.stringify({
    module: 'M',
    version: 5,
    decls: { bad: [1, 2], good: [1, 0, 2, 0, 1, 4, 1, 7] },
    references: {},
  });
  const f = parseIlean(src);
  assert.deepEqual(f.decls.map((d) => d.name), ['good']);
});

test('maps a module name to its .ilean path', () => {
  assert.equal(
    ileanPathForModule('/w/.lake/build/lib/lean', 'Playground.Basic'),
    '/w/.lake/build/lib/lean/Playground/Basic.ilean',
  );
});
