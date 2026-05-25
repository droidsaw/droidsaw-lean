/-
# Lattice — Kleene ascending chain

`propagation_monotonic`: iterating a monotone operator from ⊥ produces an
ascending chain. Backs the fixed-point iteration in the dex const-folder
(`resolve_consts`) and the Hermes SSA taint tracker — if either is ever
refactored to a worklist variant that breaks monotonicity, this theorem
fails to apply and the dataflow termination argument no longer holds.

RUST: droidsaw_dex::types::resolve_consts, droidsaw_hermes SSA taint tracker
-/

/-- A type with a partial order and a least element ⊥. -/
class BotPreorder (α : Type _) where
  le       : α → α → Prop
  bot      : α
  bot_le   : ∀ x, le bot x
  le_trans : ∀ {a b c : α}, le a b → le b c → le a c

/-- Iterate f exactly n times starting from x. -/
def nIter {α : Type _} (f : α → α) : Nat → α → α
  | 0,   x => x
  | n+1, x => f (nIter f n x)

/-- Iterating a monotone function from ⊥ produces an ascending chain.
    Backs the fixed-point iteration in droidsaw-dex and droidsaw-hermes. -/
theorem propagation_monotonic {α : Type _} [B : BotPreorder α]
    (f : α → α) (h : ∀ {a b}, B.le a b → B.le (f a) (f b)) (n : Nat) :
    B.le (nIter f n B.bot) (nIter f (n + 1) B.bot) := by
  induction n with
  | zero      => exact B.bot_le _
  | succ n ih => exact h ih
