# Lean Dependency Graph

A (mostly vibe-coded) VS Code extension that visualizes the theorem/definition dependency graph of
a Lean 4 project.

Ported from `rocq-graph-viz`, which does the same for Rocq/Coq.

---

<img width="974" height="736" alt="image" src="https://github.com/user-attachments/assets/a0879889-6a45-4a39-932c-8076327846fc" />

---

## Install

Paste into a terminal:

```bash
curl -sL https://github.com/andrew-spears/lean-dependency-graph/raw/main/lean-graph-viz-0.1.0.vsix -o /tmp/lean-graph-viz.vsix && code --install-extension /tmp/lean-graph-viz.vsix
```

Then reload VS Code.

Alternatively, download the `.vsix` from the repo and run
**Extensions: Install from VSIX...** from the command palette.

---

## Quick start

1. Open a Lake workspace containing your `.lean` files.
2. Run `lake build`. The graph is built from `.ilean` files, which Lake only
   writes on a successful build.
3. Open a `.lean` file and run **Lean Graph: Show Dependency Graph** from the
   command palette.

By default the graph follows your **active editor**. To pin it to a fixed set
of files instead, set `leanGraph.focusFiles`.

### Other features:

Focus a node by shift-clicking, which filters the graph to show only a neighborhood around it. You can shift-click more nodes to add them to the focus set.

Use the edge matrix to edit what kinds of edges and nodes are shown, and hide transitive edges to make the hierarchy more readable.

Use the snapshots feature to save a view of the graph for later reference.

Use screenshot mode to hide the UI overlay.

---

## Interpreting the graph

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
| dashed | **proof only** — used in proof, but absent from the statement/type                 |

This is practically useful for distinguishing how definitions build on each other separately from how theorems are proved.

### Layout

The graph uses a single layered (Sugiyama-style) hierarchy: top-level theorems
at the top, base definitions at the bottom, with disconnected components packed
side by side.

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
