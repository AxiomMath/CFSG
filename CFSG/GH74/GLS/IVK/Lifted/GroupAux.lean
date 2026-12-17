module

public import Mathlib.Tactic.Group
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.GroupAction.Basic
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement_4
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

public section

namespace CFSG.GH74.GLS.IVK.Lifted

open Subgroup

section Zpow

variable {G : Type} [Group G]

theorem eq_one_or_eq_of_mem_sup_zpowers [Finite G] {O : Subgroup G} {z u : G} (hz2 : z * z = 1)
    (hOodd : Odd (Nat.card ↥O)) (hzO : ∀ n ∈ O, z * n = n * z) (hu : u ∈ O ⊔ zpowers z)
    (hu2 : u * u = 1) : u = 1 ∨ u = z := by
  obtain ⟨o, ho, i, rfl⟩ := exists_mul_zpow_of_mem_sup (normalizer_of_commute hzO) hu
  rcases zpow_eq_one_or_eq hz2 i with h | h
  · rw [h, mul_one] at hu2 ⊢
    left
    exact eq_one_of_sq_eq_one_of_mem_odd hOodd ho hu2
  · rw [h] at hu2 ⊢
    right
    have hoo : o * o = 1 := by
      have hzo : z * o = o * z := hzO o ho
      calc o * o = o * o * (z * z) := by rw [hz2, mul_one]
        _ = o * (o * z) * z := by group
        _ = o * (z * o) * z := by rw [hzo]
        _ = o * z * (o * z) := by group
        _ = 1 := hu2
    have := eq_one_of_sq_eq_one_of_mem_odd hOodd ho hoo
    rw [this, one_mul]

end Zpow

end CFSG.GH74.GLS.IVK.Lifted
