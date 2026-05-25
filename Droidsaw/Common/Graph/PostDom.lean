/-
# Post-dominator order

- `PostDominates.refl`: every node post-dominates itself.
- `PostDominates.antisymm`: post-domination is antisymmetric (requires
  `CFG.acyclic`).
- `immediate_postdom_unique`: every node has at most one immediate
  post-dominator.

The inductive `PostDom.node` / `PostDom.exit` type (defined in
`Common/Graph/Spec.lean`) replaces the `u32::MAX` sentinel pattern used
by the Rust implementation, eliminating out-of-band-index bugs by
construction. The substantive claim lives in the type itself; no
separate wrapper theorem is required.

RUST: droidsaw_common::graph::post_dominators_with_virtual_exit, droidsaw_common::PostDom
-/

import Droidsaw.Common.Graph.Spec
import Droidsaw.Common.Graph.Path

variable {N : Type _} [DecidableEq N] [Ord N]

-- ── Post-domination relation ─────────────────────────────────────────────────

/-- Post-domination: n post-dominates m in G iff every path from m to
    any exit passes through n.  Exits are nodes with no successors. -/
def PostDominates (G : CFG N) (n m : N) : Prop :=
  ∀ (exit : N), G.succs exit = [] →
  ∀ p : Path G m exit, n ∈ p.vertices

/-- Reflexivity: every node post-dominates itself. -/
theorem PostDominates.refl (G : CFG N) (n : N) :
    PostDominates G n n := by
  intro exit _ p
  induction p with
  | single m => simp [Path.vertices]
  | cons m _ _ _ ih => simp [Path.vertices]

-- ── Antisymmetry via CFG acyclicity ──────────────────────────────────────────

/-- Post-domination is antisymmetric in an acyclic CFG.
    Proof: assume m post-doms n and n post-doms m with m ≠ n.
    Take any path p: n → exit.  p passes through m (by h_mn), giving
    prefix p1: n→m and suffix p2: m→exit.  p2 passes through n (by h_nm),
    giving a sub-prefix p2a: m→n.  Since m ≠ n, p1 starts with a real edge
    n→a₁.  Appending p1.tail and p2a gives a path a₁→n, contradicting
    CFG.acyclic on edge n→a₁. -/
theorem PostDominates.antisymm (G : CFG N)
    (h_acyclic : G.acyclic)
    (n m : N)
    (h_ne : n ≠ m)
    (h_reach : ∃ exit, G.succs exit = [] ∧ Nonempty (Path G n exit))
    (h_mn : PostDominates G m n)
    (h_nm : PostDominates G n m) :
    False := by
  obtain ⟨exit, h_exit, ⟨p⟩⟩ := h_reach
  -- p passes through m
  have hm_in : m ∈ p.vertices := h_mn exit h_exit p
  obtain ⟨p1, p2⟩ := Path.splitAux m p hm_in
  -- p1 : Path G n m,  p2 : Path G m exit
  -- p2 passes through n
  have hn_in : n ∈ p2.vertices := h_nm exit h_exit p2
  obtain ⟨p2a, _⟩ := Path.splitAux n p2 hn_in
  -- p2a : Path G m n
  -- p1 is a path n → m; since n ≠ m it cannot be a single step
  match p1 with
  | .single _ =>
    -- single implies n = m, contradicts h_ne
    exact h_ne rfl
  | .cons _ a₁ h_edge p1' =>
    -- h_edge : a₁ ∈ G.succs n
    -- p1' : Path G a₁ m,  p2a : Path G m n
    -- Path.append p1' p2a : Path G a₁ n — contradicts acyclicity on n→a₁
    exact h_acyclic n a₁ h_edge ⟨Path.append p1' p2a⟩

-- ── Immediate post-dominator ─────────────────────────────────────────────────

/-- n is the immediate post-dominator of m:
    n properly post-dominates m, and n post-dominates every other
    proper post-dominator of m (n is "closest" to m in the post-dom order). -/
def ImmediatePostDom (G : CFG N) (m n : N) : Prop :=
  n ≠ m ∧
  PostDominates G n m ∧
  ∀ k, PostDominates G k m → k ≠ m → PostDominates G n k

/-- The immediate post-dominator is unique.
    Proof: given two immediate post-dominators n₁ and n₂ of m,
    each post-dominates the other (by the immediacy condition applied
    to the other).  By PostDominates.antisymm (needs acyclic CFG and
    reachability of m to some exit), n₁ = n₂. -/
theorem immediate_postdom_unique (G : CFG N)
    (h_acyclic : G.acyclic)
    (m n₁ n₂ : N)
    (h_reach_m : ∃ exit, G.succs exit = [] ∧ Nonempty (Path G m exit))
    (h₁ : ImmediatePostDom G m n₁)
    (h₂ : ImmediatePostDom G m n₂) :
    n₁ = n₂ := by
  -- Each is the closest post-dom, so each post-doms the other
  have hn₁n₂ : PostDominates G n₁ n₂ := h₁.2.2 n₂ h₂.2.1 h₂.1
  have hn₂n₁ : PostDominates G n₂ n₁ := h₂.2.2 n₁ h₁.2.1 h₁.1
  -- Use by_cases on n₁ = n₂; the false case leads to contradiction via antisymm
  by_cases h_eq : n₁ = n₂
  · exact h_eq
  · exfalso
    obtain ⟨exit, h_exit, ⟨p_m⟩⟩ := h_reach_m
    have hn₁_in : n₁ ∈ p_m.vertices := h₁.2.1 exit h_exit p_m
    obtain ⟨_, p_n₁⟩ := Path.splitAux n₁ p_m hn₁_in
    exact PostDominates.antisymm G h_acyclic n₁ n₂ h_eq
      ⟨exit, h_exit, ⟨p_n₁⟩⟩ hn₂n₁ hn₁n₂
