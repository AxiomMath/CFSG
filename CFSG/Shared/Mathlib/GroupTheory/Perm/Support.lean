module

public import Mathlib.GroupTheory.Perm.Support.Basic
public import Mathlib.GroupTheory.Perm.Support.Disjoint
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.Perm.Support.NoncommProd

namespace CFSG.HardMathSupport.RichardWeiss.ExceptionalClosure.AutSym
open Equiv
open Equiv.Perm
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
public theorem eq_swap_of_isSwap {t : Perm α} (ht : t.IsSwap) {p : α} (hp : t p ≠ p) :
    t = swap p (t p) := by
  obtain ⟨x, y, hxy, rfl⟩ := ht
  by_cases h1 : p = x
  · subst h1; simp
  · by_cases h2 : p = y
    · subst h2; simp [swap_comm]
    · exact absurd (swap_apply_of_ne_of_ne h1 h2) hp

end CFSG.HardMathSupport.RichardWeiss.ExceptionalClosure.AutSym
