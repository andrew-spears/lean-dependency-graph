# Lean Dependency Graph

A (mostly vibe-coded) VS Code extension that visualizes the theorem/definition dependency graph of
a Lean 4 project — Obsidian-style. Reads Lake's `.ilean` build artifacts
directly and does **not** require any changes to your Lean source.

Ported from `rocq-graph-viz`, which does the same for Rocq/Coq.

---

<img width="974" height="736" alt="image" src="https://github.com/user-attachments/assets/a0879889-6a45-4a39-932c-8076327846fc" />


## What it shows

- **Nodes**: definitions, theorems, abbreviations, inductives, structures,
  classes, instances, and (optionally) constructors and structure fields.
- **Edges**: `X → Y` when `X` references `Y`. Imported declarations
  (Mathlib, core) are hidden by default and can be shown as leaf nodes.
- Lean-generated declarations (`.proof_1`, `casesOn`, `noConfusion`, …) are
  excluded.

Nodes are color-coded by kind:

- 🔵 Definition
- 🟢 Theorem / Lemma
- 🟠 Inductive
- 🟡 Structure / Class
- 🩵 Instance
- 🟣 Constructor / Field

Edges are styled by **where** the dependency is referenced:

| Style  | Meaning                                                                            |
| ------ | ---------------------------------------------------------------------------------- |
| solid  | **used in the statement** — structural; the declaration can't be stated without it |
| dashed | **proof only** — used to prove it, but absent from the statement                   |

This is a style distinction rather than a visibility filter by default, so
focusing a node never shows a neighbour whose connecting edge is hidden. To
actually filter, use the **Edges** popover — its reference-type toggles, kind
matrix, and transitive-edge option govern both what's drawn _and_ what focus
mode traverses.

### Layout

The graph uses a single layered (Sugiyama-style) hierarchy: top-level theorems
at the top, base definitions at the bottom, with disconnected components packed
side by side.

**Hide transitive (skip) edges**, under the Edges popover, drops any edge
implied by a longer path — if A→B and B→C exist, the shortcut A→C is hidden.
This is the graph's _transitive reduction_, and it makes the hierarchy read as
clean single-step layers. It is computed relative to the other edge filters, so
hiding a kind can legitimately bring a shortcut back as the only surviving
route.

---

## Quick start

1. Open a Lake workspace containing your `.lean` files.
2. Run `lake build`. The graph is built from `.ilean` files, which Lake only
   writes on a successful build.
3. Open a `.lean` file and run **Lean Graph: Show Dependency Graph** from the
   command palette.

By default the graph follows your **active editor**. To pin it to a fixed set
of files instead, set `leanGraph.focusFiles`.

---

## How it works

Lean's language server writes a `.ilean` JSON sidecar next to each `.olean`
to power find-references. It contains, per module:

- `decls` — every top-level declaration with its full range and the range of
  its identifier.
- `references` — every referenced constant, and for each usage, **the
  declaration that encloses it**.

That last field is what makes this straightforward: the enclosing declaration
of every reference is recorded explicitly, so building the edge set is a
direct read rather than an inference. (The Coq port has to binary-search a
sorted table of definition byte-ranges to attribute each reference.)

Two things `.ilean` does _not_ record, which are recovered from the source
text in `src/source.ts`:

- **Declaration kind** — inferred from the leading keyword, skipping doc
  comments and attributes.
- **Statement/proof boundary** — the first top-level `:=`, `by`, or `where`,
  tracking bracket depth so `(h : p := q)`, `⟨a, b⟩`, and `elsewhere` don't
  produce false boundaries.

### Caveats

- **Requires a successful `lake build`.** The graph reflects the last build,
  not unsaved edits. Files modified since their last build are flagged in the
  UI (detected by mtime, since `.ilean` carries no source digest).
- Constructors and structure fields appear only in `references`, not `decls`,
  so they're recovered from locally-defined reference entries.
- Kind inference is syntactic and may mislabel unusual declarations.

---

## Settings

| Setting                       | Default | Description                                                                      |
| ----------------------------- | ------- | -------------------------------------------------------------------------------- |
| `leanGraph.focusFiles`        | `[]`    | Workspace-relative `.lean` paths to graph. Empty = follow the active editor.     |
| `leanGraph.ileanFileLocation` | `auto`  | Where to find `.ilean` files. `auto` probes the standard Lake build directories. |
| `leanGraph.showConstructors`  | `false` | Show constructors and structure fields as nodes.                                 |
| `leanGraph.showExternalDeps`  | `false` | Show imported (Mathlib/core) declarations as leaf nodes.                         |

---

## Development

```sh
npm install
npm run build       # bundle extension + webview
npm run test:unit   # unit tests
npm run compile     # typecheck only
```

---

## Attribution

`media/lean4.tmLanguage.json` is the syntax grammar from the official
[`vscode-lean4`](https://github.com/leanprover/vscode-lean4) extension,
used under Apache-2.0. See `media/LICENSE.lean4-grammar.txt`.
