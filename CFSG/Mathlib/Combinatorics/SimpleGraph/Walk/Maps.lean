module

public import Init.Core
public import Init.Data.Bool
public import Init.SimpLemmas
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Supplementary lemmas for `Mathlib.Combinatorics.SimpleGraph.Walk.Maps`

Lemmas about notions from `Mathlib.Combinatorics.SimpleGraph.Walk.Maps` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

section

variable {V : Type u} {Γ : SimpleGraph V} {c : V → Bool}

theorem walk_even_iff (hc : ∀ a b, Γ.Adj a b → c a ≠ c b) {a b : V} (w : Γ.Walk a b) :
    c a = c b ↔ Even w.length := by
  induction w with
  | nil => simp
  | @cons a a' b h w ih =>
    have h1 := hc a a' h
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    cases ha : c a <;> cases ha' : c a' <;> cases hb : c b <;> simp_all

end

end CFSG
