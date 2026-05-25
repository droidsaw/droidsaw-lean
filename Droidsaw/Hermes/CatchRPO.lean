/-
# Hermes CFG — catch-block RPO ordering

`catch_after_try`: the catch handler appears after the try-region blocks
in any RPO satisfying `IsRPO`. The proof is by definition of `IsRPO`,
which encodes the exception ordering guarantee directly. `ExcEdge` is
an abstract relation (a parameter); the ordering is part of `IsRPO`'s
contract, not derived from graph reachability.

The theorem is "by construction": it formalizes the claim that any RPO
satisfying `IsRPO` orders catches after their tries. The Rust builder's
separate obligation — that the RPO it produces actually satisfies
`IsRPO` — is enforced by `debug_assert!(handler_pos > try_pos)` at the
end of RPO construction in `cfg.rs`. The Lean side covers the structural
claim; the runtime gauge covers the builder.

RUST: droidsaw_hermes::decompile::cfg::Cfg::build
-/

import Droidsaw.Common.Graph.Spec

variable {N : Type _} [DecidableEq N] [Ord N]

/-- An exception edge relation on CFG nodes (abstract — the Hermes CFG carries
    a concrete exc_handler map; we treat it as a binary predicate here). -/
abbrev ExcEdgeRel (N : Type _) := N → N → Prop

/-- RPO ordering predicate:
    1. entry is first
    2. no duplicates
    3. for every exception edge (src → handler), src appears strictly before
       handler in the RPO list

    The Rust builder guarantees property 3 by appending unreachable catch blocks
    after the normal DFS post-order walk, sorted by BlockId. -/
def IsRPO (G : CFG N) (exc : ExcEdgeRel N) (rpo : List N) : Prop :=
  rpo.head? = some G.entry ∧
  rpo.Nodup ∧
  ∀ src handler, exc src handler → src ∈ rpo → handler ∈ rpo →
    rpo.idxOf src < rpo.idxOf handler

/-- Catch-block ordering: if (src, handler) is an exception edge and both
    appear in an IsRPO list, then src comes strictly before handler.
    Follows immediately from the third component of IsRPO. -/
theorem catch_after_try (G : CFG N) (exc : ExcEdgeRel N) (rpo : List N)
    (src handler : N)
    (h_rpo      : IsRPO G exc rpo)
    (h_exc      : exc src handler)
    (h_src_mem  : src ∈ rpo)
    (h_hdlr_mem : handler ∈ rpo) :
    rpo.idxOf src < rpo.idxOf handler :=
  h_rpo.2.2 src handler h_exc h_src_mem h_hdlr_mem
