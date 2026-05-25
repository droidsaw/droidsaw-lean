# droidsaw-lean

Lean 4 proofs of decompiler invariants for [droidsaw](https://github.com/droidsaw/droidsaw). The Rust side carries the type-system lints, fuzz targets, and Kani harnesses; Lean carries the statements that quantify over arbitrary input length or arbitrary CFG shape — out of Kani's bounded reach — and stay structural rather than arithmetic.

20 proved theorems. No `sorry`, no `axiom`, no executable code.

This is a Lake workspace (`lakefile.lean`); it is not in the Rust dependency graph and not loaded by any sibling crate at build time.

## What's proved

20 theorems across 6 source files. Counts produced by `grep -cE '^(theorem|lemma)' Droidsaw/**/*.lean`.

A seventh file, `Droidsaw/Common/Graph/Spec.lean`, holds the relational definitions every graph theorem is stated over (`CFG`, `CFG.acyclic`, `Dominates`, `PostDom`, `Path`) and declares no theorems itself.

| File | Theorems | What it proves |
|---|---|---|
| `Droidsaw/Apk/AXML.lean` | 3 | `axml_parse_terminates`, `axml_total`, `axml_rejects_escher`. Chunk-walk terminates; parser returns ok or err on any byte list; parse result is acyclic (no element is its own descendant). Backs `droidsaw_apk::binary_xml::BinaryXml::decode`. |
| `Droidsaw/Common/Graph/Path.lean` | 6 | `Path.vertices_nonempty`, `Path.vertices_head`, `Path.endpoint_mem`, `Path.source_mem`, `Path.append_vertices`, `Path.split_vertices_sub`. Path-structure lemmas used by the dominator and post-dominator proofs. |
| `Droidsaw/Common/Graph/Dominators.lean` | 6 | `Dominates.refl`, `Dominates.entry`, `Dominates.trans`, `Dominates.antisymm`, `Dominates.total`, `immediate_dom_unique`. The dominator relation is a partial order; immediate dominators are unique. Backs `dominators_with_rpo` in `droidsaw-common`. CHK algorithm soundness (the iterative-fixpoint-equals-meet correspondence — see CompCert `Dominators.v` for the published Kildall-style proof) is enforced at runtime by `debug_assert!(rpo[0] == entry)` plus fuzz + naive-oracle differential testing, not by a theorem here. |
| `Droidsaw/Common/Graph/PostDom.lean` | 3 | `PostDominates.refl`, `PostDominates.antisymm`, `immediate_postdom_unique`. The inductive `PostDom.node` / `PostDom.exit` type in `Spec.lean` replaces the Rust implementation's `u32::MAX` sentinel by construction. Backs `post_dominators_with_virtual_exit` in `droidsaw-common`. |
| `Droidsaw/Common/Lattice.lean` | 1 | `propagation_monotonic`. A monotone operator iterated from ⊥ produces an ascending chain. Backs `resolve_consts` in `droidsaw-dex` and the Hermes SSA taint tracker. |
| `Droidsaw/Hermes/CatchRPO.lean` | 1 | `catch_after_try`. The catch handler appears after the try-region blocks in any RPO that satisfies `IsRPO`. Backs the exception-edge ordering in `droidsaw-hermes` `cfg.rs`. |

## Verify locally

```sh
cd droidsaw-lean
lake build                                      # build every theorem
lake build Droidsaw.Common.Graph.Dominators     # one module
```

Cold build downloads Mathlib (~800 compilation jobs); subsequent builds are incremental.

Per-file theorem count, reproducible:

```sh
for f in Droidsaw/**/*.lean; do
  echo "$f $(grep -cE '^(theorem|lemma)' "$f")"
done
```

## Lean ↔ Rust correspondence

The Lean side establishes that the algorithm has the property. The Rust side establishes that the implementation is the algorithm — verified independently by `#![deny(clippy::unwrap_used, ...)]`, fuzz targets, fixture ratchets, and Kani. Each `.lean` file names the Rust function it backs in a header comment (look for `RUST:` lines). Correspondences are maintained by hand; when a Rust invariant changes, the relevant `.lean` file is updated.

## Lean ↔ Kani migration

Kani performs bounded model checking on decidable input domains. When a statement that lived here fits Kani's bounded reach, the Lean file is retired and the obligation moves to a Kani harness in the consuming Rust crate. Past migrations include signing-block constants and MUTF-8 / SSA codec roundtrips.

A second retirement path applies to theorems whose proofs are tautologies over placeholder models (statements of type `True := trivial`, `sorry`-stubbed obligations, or proofs over empty-list stand-ins). Those are deleted outright, with the invariant left to the Rust side where it is enforced by the type system, the call graph, or a runtime gauge. Examples: the APK audit-determinism / signing-partition pair (production partition lives in `droidsaw_common::finding::GaugeClass::of`; signing exclusion is enforced by the call graph of `Apk::audit_security_at_inner`); CHK dominator-algorithm soundness (CompCert `Dominators.v` is the established formalization; the Rust side carries the runtime `debug_assert!` + naive-oracle differential test).

## Toolchain

Pinned at `leanprover/lean4:v4.29.0` (`lean-toolchain`). Mathlib pinned to the matching `v4.29.0` tag in `lakefile.lean`. Both pins move together or not at all.

## Layout

```
droidsaw-lean/
├── lakefile.lean                 Lake package + Mathlib v4.29.0 pin
├── lean-toolchain                leanprover/lean4:v4.29.0
├── Droidsaw.lean                 root index — imports every module below
└── Droidsaw/
    ├── Apk/
    │   └── AXML.lean
    ├── Common/
    │   ├── Graph/
    │   │   ├── Spec.lean          relational definitions
    │   │   ├── Path.lean
    │   │   ├── Dominators.lean
    │   │   └── PostDom.lean
    │   └── Lattice.lean
    └── Hermes/
        └── CatchRPO.lean
```

## License

BSD-3-Clause.
