/-
# Dominator tree — structural foundations, antisymmetry, chain property

The dominator relation is a partial order on a CFG with `entry`:

- `Dominates.refl`, `Dominates.entry` follow from path structure.
- `Dominates.trans` is proved via `Path.splitAux`.
- `Dominates.antisymm` is proved via `CFG.acyclic` plus `Path.append`.
- `Dominates.total` is the chain property: the dominators of `n` are
  totally ordered.
- `immediate_dom_unique` follows from `Dominates.antisymm`.

CHK algorithm soundness (the iterative-fixpoint-equals-meet correspondence)
is not mechanized here. The closest published formalization is CompCert
`Dominators.v` (Lengauer-Tarjan variant proved via Kildall's framework);
the Rust implementation is backed at runtime by
`debug_assert!(rpo[0] == entry)` in `dominators_with_rpo` plus fuzz +
naive-oracle differential testing.

RUST: droidsaw_common::graph::dominators, dominators_with_rpo
LEAN: builds on Droidsaw.Common.Graph.Spec, Droidsaw.Common.Graph.Path
-/

import Droidsaw.Common.Graph.Spec
import Droidsaw.Common.Graph.Path

variable {N : Type _} [DecidableEq N] [Ord N]

-- ── Structural foundations ───────────────────────────────────────────────────

/-- Every node dominates itself.
    n is the endpoint of every path entry→n, so it's always in vertices. -/
theorem Dominates.refl (G : CFG N) (n : N) : Dominates G n n :=
  fun p => Path.endpoint_mem p

/-- The entry dominates every reachable node.
    G.entry is the source of every path from entry, so it's always in vertices. -/
theorem Dominates.entry (G : CFG N) (n : N) : Dominates G G.entry n :=
  fun p => Path.source_mem p

/-- Domination is transitive. -/
theorem Dominates.trans (G : CFG N) {a b c : N}
    (hab : Dominates G a b) (hbc : Dominates G b c) : Dominates G a c := by
  intro p
  have hb_in_p : b ∈ p.vertices := hbc p
  exact Path.split_vertices_sub b p hb_in_p (hab (Path.splitAux b p hb_in_p).1)

-- ── Antisymmetry via CFG acyclicity ─────────────────────────────────────────

/-- Domination is antisymmetric in an acyclic CFG.
    Proof mirrors PostDominates.antisymm:
    Take path p: entry → n.  p passes through m (h_mn), giving
    prefix p1: entry→m and suffix p2: m→n.  p1 passes through n (h_nm),
    giving sub-suffix p1b: n→m.  Since m ≠ n, p1b has first edge n→a₁.
    Appending p1b.tail and p2 gives a₁→n, contradicting acyclicity on n→a₁. -/
theorem Dominates.antisymm (G : CFG N)
    (h_acyclic : G.acyclic)
    (n m : N)
    (h_ne : n ≠ m)
    (h_reach : Nonempty (Path G G.entry n))
    (h_mn : Dominates G m n)
    (h_nm : Dominates G n m) :
    False := by
  obtain ⟨p⟩ := h_reach
  have hm_in : m ∈ p.vertices := h_mn p
  obtain ⟨p1, p2⟩ := Path.splitAux m p hm_in
  -- p1 : Path G entry m,  p2 : Path G m n
  have hn_in : n ∈ p1.vertices := h_nm p1
  obtain ⟨_, p1b⟩ := Path.splitAux n p1 hn_in
  -- p1b : Path G n m
  match p1b with
  | .single _ =>
    exact h_ne rfl
  | .cons _ a₁ h_edge p1b' =>
    -- h_edge : a₁ ∈ G.succs n
    -- Path.append p1b' p2 : Path G a₁ n — contradicts acyclicity on n→a₁
    exact h_acyclic n a₁ h_edge ⟨Path.append p1b' p2⟩

-- ── Immediate dominator ──────────────────────────────────────────────────────

/-- m is the immediate dominator of n:
    m properly dominates n, and m is dominated by every other proper
    dominator of n (m is the deepest, i.e., closest to n). -/
def ImmediateDom (G : CFG N) (n m : N) : Prop :=
  m ≠ n ∧
  Dominates G m n ∧
  ∀ k, Dominates G k n → k ≠ n → Dominates G k m ∨ k = m

/-- The immediate dominator is unique.
    Proof: each of m₁ and m₂ dominates the other (by immediacy applied
    to the other as a proper dominator of n); Dominates.antisymm then
    gives m₁ = m₂. -/
theorem immediate_dom_unique (G : CFG N)
    (h_acyclic : G.acyclic)
    (n m₁ m₂ : N)
    (h_reach_n : Nonempty (Path G G.entry n))
    (h₁ : ImmediateDom G n m₁)
    (h₂ : ImmediateDom G n m₂) :
    m₁ = m₂ := by
  have hm₁m₂ := h₁.2.2 m₂ h₂.2.1 h₂.1   -- Dominates G m₂ m₁ ∨ m₂ = m₁
  have hm₂m₁ := h₂.2.2 m₁ h₁.2.1 h₁.1   -- Dominates G m₁ m₂ ∨ m₁ = m₂
  cases hm₁m₂ with
  | inr h_eq => exact h_eq.symm
  | inl h₁₂  =>
    cases hm₂m₁ with
    | inr h_eq => exact h_eq
    | inl h₂₁  =>
      -- both m₁ and m₂ mutually dominate; use by_cases then antisymm
      by_cases h_eq : m₁ = m₂
      · exact h_eq
      · exfalso
        obtain ⟨p⟩ := h_reach_n
        obtain ⟨p_to_m₂, _⟩ := Path.splitAux m₂ p (h₂.2.1 p)
        exact Dominates.antisymm G h_acyclic m₂ m₁ (Ne.symm h_eq) ⟨p_to_m₂⟩ h₂₁ h₁₂

-- ── Chain property ──────────────────────────────────────────────────────────

/-- The dominators of n form a chain: if d₁ and d₂ both dominate n, one dominates
    the other.  Proof: if ¬Dominates G d₁ d₂, extract a witness path p: entry→d₂
    with d₁ ∉ p.  For any q: entry→d₁, the concatenation q++s₁ (where s₁: d₁→n)
    hits d₂ by h₂, so d₂ ∈ s₁.  Split s₁ at d₂ → s₁a: d₁→d₂.  Then p++s₁b
    (where s₁b: d₂→n) hits d₁ by h₁, d₁ ∉ p → d₁ ∈ s₁b.  Split s₁b at d₁ → s₁ba:
    d₂→d₁.  Now s₁a: d₁→d₂ and s₁ba: d₂→d₁ form a cycle — contradicts acyclicity. -/
theorem Dominates.total (G : CFG N)
    (h_acyclic : G.acyclic)
    (d₁ d₂ n : N)
    (h_reach_n : Nonempty (Path G G.entry n))
    (h₁ : Dominates G d₁ n)
    (h₂ : Dominates G d₂ n) :
    Dominates G d₁ d₂ ∨ Dominates G d₂ d₁ := by
  by_cases h_eq : d₁ = d₂
  · subst h_eq; exact Or.inl (Dominates.refl G d₁)
  · by_cases hd₁d₂ : Dominates G d₁ d₂
    · exact Or.inl hd₁d₂
    · right
      rw [Dominates] at hd₁d₂
      obtain ⟨p, hd₁_notin_p⟩ := Classical.not_forall.mp hd₁d₂
      -- p : Path G G.entry d₂,  hd₁_notin_p : d₁ ∉ p.vertices
      obtain ⟨r⟩ := h_reach_n
      obtain ⟨_, s₁⟩ := Path.splitAux d₁ r (h₁ r)
      -- s₁ : Path G d₁ n
      intro q  -- q : Path G G.entry d₁, goal: d₂ ∈ q.vertices
      -- Path q ++ s₁ : entry → n; h₂ says d₂ is on it
      have hd₂_in := h₂ (Path.append q s₁)
      rw [Path.append_vertices] at hd₂_in
      rcases List.mem_append.mp hd₂_in with hq | hs₁t
      · exact hq
      · -- d₂ ∈ s₁.vertices.tail ⊆ s₁.vertices
        have hd₂_s₁ : d₂ ∈ s₁.vertices := by
          cases s₁ with
          | single _ => simp [Path.vertices] at hs₁t
          | cons src mid edge tail =>
            simp only [Path.vertices] at hs₁t ⊢
            exact List.mem_cons.mpr (Or.inr hs₁t)
        obtain ⟨s₁a, s₁b⟩ := Path.splitAux d₂ s₁ hd₂_s₁
        -- s₁a : d₁ → d₂,  s₁b : d₂ → n
        -- Path p ++ s₁b : entry → n; h₁ says d₁ is on it
        have hd₁_in := h₁ (Path.append p s₁b)
        rw [Path.append_vertices] at hd₁_in
        rcases List.mem_append.mp hd₁_in with hp | hs₁bt
        · exact absurd hp hd₁_notin_p
        · -- d₁ ∈ s₁b.vertices.tail ⊆ s₁b.vertices
          have hd₁_s₁b : d₁ ∈ s₁b.vertices := by
            cases s₁b with
            | single _ => simp [Path.vertices] at hs₁bt
            | cons src mid edge tail =>
              simp only [Path.vertices] at hs₁bt ⊢
              exact List.mem_cons.mpr (Or.inr hs₁bt)
          obtain ⟨s₁ba, _⟩ := Path.splitAux d₁ s₁b hd₁_s₁b
          -- s₁a : d₁ → d₂,  s₁ba : d₂ → d₁  →  cycle on d₁
          match s₁a with
          | .single _ => exact absurd rfl h_eq  -- d₁ = d₂ contradicts h_eq
          | .cons _ a₁ h_edge s₁a' =>
            -- h_edge : a₁ ∈ G.succs d₁,  Path.append s₁a' s₁ba : a₁ → d₁
            exact (h_acyclic d₁ a₁ h_edge ⟨Path.append s₁a' s₁ba⟩).elim

