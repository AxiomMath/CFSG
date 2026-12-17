module

public import Mathlib.GroupTheory.Nilpotent
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Lattice_2

public section

namespace CFSG.Quasithin

namespace E217R3

variable {X : Type*} [Group X]

theorem commute_closure {a b c : X} (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a)
    (hca : c * a = a * c) (hcb : c * b = b * c) :
    ∀ x ∈ Subgroup.closure ({a, b} : Set X), c * x = x * c := by
  intro x hx
  rcases RankThree.PartTwo.Sec21.Hering214.klein_closure ha hb hab x hx with h | h | h | h <;> rw [h]
  · simp
  · exact hca
  · exact hcb
  · calc c * (a * b) = (c * a) * b := by group
      _ = (a * c) * b := by rw [hca]
      _ = a * (c * b) := by group
      _ = a * (b * c) := by rw [hcb]
      _ = (a * b) * c := by group

theorem closure_sq {a b : X} (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a) :
    ∀ x ∈ Subgroup.closure ({a, b} : Set X), x * x = 1 := by
  intro x hx
  rcases RankThree.PartTwo.Sec21.Hering214.klein_closure ha hb hab x hx with h | h | h | h <;> rw [h]
  · simp
  · exact ha
  · exact hb
  · calc (a * b) * (a * b) = a * (b * a) * b := by group
      _ = a * (a * b) * b := by rw [← hab]
      _ = (a * a) * (b * b) := by group
      _ = 1 := by rw [ha, hb, one_mul]

theorem closure_comm {a b : X} (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a) :
    ∀ x ∈ Subgroup.closure ({a, b} : Set X), ∀ y ∈ Subgroup.closure ({a, b} : Set X),
      x * y = y * x := by
  intro x hx y hy
  have hba : b * a = a * b := hab.symm
  rcases RankThree.PartTwo.Sec21.Hering214.klein_closure ha hb hab y hy with h | h | h | h <;> rw [h]
  · simp
  · exact (commute_closure ha hb hab rfl hab x hx).symm
  · exact (commute_closure ha hb hab hba rfl x hx).symm
  · have h1 := commute_closure ha hb hab (c := a) rfl hab x hx
    have h2 := commute_closure ha hb hab (c := b) hba rfl x hx
    calc x * (a * b) = (x * a) * b := by group
      _ = (a * x) * b := by rw [← h1]
      _ = a * (x * b) := by group
      _ = a * (b * x) := by rw [← h2]
      _ = (a * b) * x := by group

theorem four_le_card_closure [Finite X] {a b : X} (ha : a * a = 1) (hb : b * b = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hne : a ≠ b) :
    4 ≤ Nat.card (Subgroup.closure ({a, b} : Set X)) := by
  set V := Subgroup.closure ({a, b} : Set X) with hV
  have haV : a ∈ V := Subgroup.subset_closure (Set.mem_insert _ _)
  have hbV : b ∈ V := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hab1 : a * b ≠ 1 := fun h => hne (by
    have := eq_inv_of_mul_eq_one_left h
    rw [this, hbi])
  have hab2 : a * b ≠ a := fun h => hb1 (by simpa using h)
  have hab3 : a * b ≠ b := fun h => ha1 (by simpa using h)
  have hsub : ({1, a, b, a * b} : Set X) ⊆ (V : Set X) := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact V.one_mem
    · exact haV
    · exact hbV
    · exact V.mul_mem haV hbV
  have hcard : ({1, a, b, a * b} : Set X).ncard = 4 := by
    have n1 : (1 : X) ∉ ({a, b, a * b} : Set X) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ha1.symm, hb1.symm, hab1.symm⟩
    have n2 : a ∉ ({b, a * b} : Set X) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hne, hab2.symm⟩
    rw [Set.ncard_insert_of_notMem n1, Set.ncard_insert_of_notMem n2, Set.ncard_pair hab3.symm]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hcard] at this
  rwa [← Nat.card_coe_set_eq] at this

end E217R3

end CFSG.Quasithin
