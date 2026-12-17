module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD

public section

namespace CFSG.GroupTheory.AltCore

open Equiv Equiv.Perm Subgroup

@[expose] def partStab {n : ℕ} (s : Setoid (Fin n)) : Subgroup (Perm (Fin n)) where
  carrier := {g | ∀ x y, s.r (g x) (g y) ↔ s.r x y}
  mul_mem' := by
    intro a b ha hb x y
    simp only [Set.mem_ofPred_eq, Perm.mul_apply] at *
    rw [ha, hb]
  one_mem' := by intro x y; simp
  inv_mem' := by
    intro a ha x y
    simp only [Set.mem_ofPred_eq] at *
    have := ha (a⁻¹ x) (a⁻¹ y)
    rw [show a (a⁻¹ x) = x from a.apply_symm_apply x,
      show a (a⁻¹ y) = y from a.apply_symm_apply y] at this
    exact this.symm

theorem mem_partStab_iff {n : ℕ} {s : Setoid (Fin n)} {g : Perm (Fin n)} :
    g ∈ partStab s ↔ ∀ x y, s.r (g x) (g y) ↔ s.r x y :=
  Iff.rfl

end CFSG.GroupTheory.AltCore

end

namespace CFSG.GroupTheory.AltCore
variable {n : ℕ} {s : Setoid (Fin n)}

public theorem exists_partner {x : Fin n} (h : Nat.card {y // s.r x y} = 2) :
    ∃ x', x' ≠ x ∧ s.r x x' ∧ ∀ y, s.r x y → y = x ∨ y = x' := by
  obtain ⟨y, hy, huniq⟩ := (Nat.card_eq_two_iff' (⟨x, s.iseqv.refl x⟩ : {y // s.r x y})).1 h
  refine ⟨y.1, fun h => hy (Subtype.ext h), y.2, fun w hw => ?_⟩
  by_cases hwx : w = x
  · exact Or.inl hwx
  · exact Or.inr (congrArg Subtype.val (huniq ⟨w, hw⟩ fun h => hwx (congrArg Subtype.val h)))

end CFSG.GroupTheory.AltCore

namespace CFSG.GroupTheory.AltCore
open Equiv
open Equiv.Perm
variable {n : ℕ} {s : Setoid (Fin n)}

public theorem rel_swap {a a' : Fin n} (h : s.r a a') (w : Fin n) : s.r (swap a a' w) w := by
  by_cases h1 : w = a
  · rw [h1, swap_apply_left]; exact s.iseqv.symm h
  · by_cases h2 : w = a'
    · rw [h2, swap_apply_right]; exact h
    · rw [swap_apply_of_ne_of_ne h1 h2]

end CFSG.GroupTheory.AltCore
