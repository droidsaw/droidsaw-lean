/-
# Graph specification — relational definitions

Abstract definitions over which all graph theorems are stated.
No algorithm code here — only the mathematical objects.

RUST: droidsaw_common::graph (Graph trait, successor/predecessor relations)
-/

/-- A directed graph with a designated entry node.
    nodes is omitted (no Mathlib import here); entry membership is an axiom. -/
structure CFG (N : Type _) [DecidableEq N] where
  entry     : N
  succs     : N → List N
  preds     : N → List N

/-- A path in G from src to dst is a non-empty list of nodes where
    consecutive pairs are connected by edges. -/
inductive Path {N : Type _} [DecidableEq N] (G : CFG N) : N → N → Type _
  | single (n : N) : Path G n n
  | cons   (n m : N) (h : m ∈ G.succs n) (p : Path G m dst) : Path G n dst

/-- The vertices visited by a path (including endpoints). -/
def Path.vertices {N : Type _} [DecidableEq N] {G : CFG N} {src dst : N} :
    Path G src dst → List N
  | .single n      => [n]
  | .cons n _ _ p  => n :: p.vertices

/-- n dominates m in G: every path from entry to m passes through n. -/
def Dominates {N} [DecidableEq N] (G : CFG N) (n m : N) : Prop :=
  ∀ p : Path G G.entry m, n ∈ p.vertices

/-- The CFG is acyclic: for every edge n→m, there is no path from m back to n.
    A graph satisfying this property admits a well-founded post-dominator
    order, which in turn gives unique immediate post-dominators. -/
def CFG.acyclic {N} [DecidableEq N] (G : CFG N) : Prop :=
  ∀ (n m : N), m ∈ G.succs n → ¬Nonempty (Path G m n)

/-- The post-dominator result type.
    RUST: droidsaw_common::PostDom -/
inductive PostDom (N : Type _)
  | node : N → PostDom N   -- immediate post-dominator is this real node
  | exit : PostDom N        -- no real convergence point
  deriving Repr

deriving instance DecidableEq for PostDom
