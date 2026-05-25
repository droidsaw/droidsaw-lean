/-
# Path utilities — split, append, prefix, vertices subset

Structural lemmas over `Path` that the dominator and post-dominator proofs
consume:

- `Path.splitAux` splits a path at an intermediate node.
- `Path.split_vertices_sub`: the split prefix's vertices are a subset of the
  original path's vertices.
- `Path.vertices_nonempty`: every path visits at least one node.
- `Path.append` concatenates two paths sharing an endpoint.
- `Path.vertices_head`, `Path.endpoint_mem`, `Path.source_mem` are the
  endpoint-membership lemmas used by dominator transitivity.

RUST: used transitively by dominator and post-dominator proofs in droidsaw-common.
-/

import Droidsaw.Common.Graph.Spec

variable {N : Type _} [DecidableEq N]

-- ── Path utilities ───────────────────────────────────────────────────

/-- Every path visits at least one node. -/
theorem Path.vertices_nonempty {G : CFG N} {a b : N} (p : Path G a b) :
    p.vertices ≠ [] := by
  cases p <;> simp [Path.vertices]

/-- The first vertex of any path is the source. -/
theorem Path.vertices_head {G : CFG N} {a b : N} (p : Path G a b) :
    p.vertices.head? = some a := by
  cases p <;> simp [Path.vertices]

/-- The endpoint b is always in a path's vertices. -/
theorem Path.endpoint_mem {G : CFG N} {a b : N} (p : Path G a b) : b ∈ p.vertices := by
  induction p with
  | single m      => simp [Path.vertices]
  | cons _ _ _ _ ih => simp [Path.vertices]; exact Or.inr ih

/-- The source a is always in a path's vertices. -/
theorem Path.source_mem {G : CFG N} {a b : N} (p : Path G a b) : a ∈ p.vertices := by
  cases p <;> simp [Path.vertices]

/-- Concatenate two paths sharing an endpoint. -/
def Path.append {G : CFG N} : ∀ {a b c : N}, Path G a b → Path G b c → Path G a c
  | _, _, _, .single _,      q => q
  | _, _, _, .cons n m h p,  q => .cons n m h (Path.append p q)

/-- The vertices of an appended path are the vertices of the first path
    followed by those of the second. -/
theorem Path.append_vertices {G : CFG N} {a b c : N}
    (p : Path G a b) (q : Path G b c) :
    (Path.append p q).vertices = p.vertices ++ q.vertices.tail := by
  induction p with
  | single _ =>
    simp only [Path.append, Path.vertices]
    cases q <;> simp [Path.vertices]
  | cons n m h p ih =>
    simp [Path.append, Path.vertices, ih q]

/-- Split a path at an intermediate node b, via structural induction.
    Uses by_cases on DecidableEq to avoid Or.casesOn-into-Type. -/
def Path.splitAux {G : CFG N} (b : N) :
    ∀ {a c : N} (p : Path G a c), b ∈ p.vertices →
    (Path G a b) × (Path G b c)
  | _, _, .single n, h => by
      simp [Path.vertices] at h
      subst h
      exact (.single b, .single b)
  | _, _, .cons n m e q, h => by
      by_cases hbn : b = n
      · subst hbn; exact (.single b, .cons b m e q)
      · have hq : b ∈ q.vertices := by
          simp [Path.vertices, List.mem_cons] at h
          exact h.resolve_left hbn
        exact (.cons n m e (Path.splitAux b q hq).1, (Path.splitAux b q hq).2)

-- Helper: what splitAux returns in the cons/head case
private theorem splitAux_cons_head {G : CFG N} {b m : N} {e : m ∈ G.succs b}
    {q : Path G m c} (h : b ∈ (Path.cons b m e q).vertices) :
    Path.splitAux b (.cons b m e q) h = (.single b, .cons b m e q) := by
  simp [Path.splitAux]

-- Helper: what splitAux returns in the cons/tail case
private theorem splitAux_cons_tail {G : CFG N} {b n m : N} (hbn : b ≠ n)
    {e : m ∈ G.succs n} {q : Path G m c} (h : b ∈ (Path.cons n m e q).vertices) :
    ∃ hq : b ∈ q.vertices,
      Path.splitAux b (.cons n m e q) h =
        (.cons n m e (Path.splitAux b q hq).1, (Path.splitAux b q hq).2) := by
  have hq : b ∈ q.vertices := by
    simp [Path.vertices, List.mem_cons] at h; exact h.resolve_left hbn
  exact ⟨hq, by simp [Path.splitAux, hbn]⟩

/-- The prefix path's vertices are a subset of the original path's vertices. -/
theorem Path.split_vertices_sub {G : CFG N} (b : N) {a c : N}
    (p : Path G a c) (h : b ∈ p.vertices) :
    (Path.splitAux b p h).1.vertices ⊆ p.vertices := by
  induction p with
  | single n =>
    simp [Path.vertices] at h
    subst h
    simp [Path.splitAux, Path.vertices]
  | cons n m e q ih =>
    by_cases hbn : b = n
    · subst hbn
      rw [splitAux_cons_head h]
      simp [Path.vertices]
    · obtain ⟨hq, heq⟩ := splitAux_cons_tail hbn h
      rw [heq]
      intro x hx
      simp only [Path.vertices] at hx
      simp only [Path.vertices, List.mem_cons]
      cases hx with
      | head => exact Or.inl rfl
      | tail _ hx' => exact Or.inr (ih hq hx')
