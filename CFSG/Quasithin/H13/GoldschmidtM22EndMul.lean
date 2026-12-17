module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Set.Card
import CFSG.Mathlib.GroupTheory.Coset.Card

public section

namespace CFSG.Quasithin.H13.GM22

open scoped Pointwise

variable {G : Type*} [Group G] [Finite G]

theorem exists_mul_eq_of_card_mul {A B D : Subgroup G} (hA : A ≤ D) (hB : B ≤ D)
    (hcard : Nat.card A * Nat.card B = Nat.card ↥(A ⊓ B) * Nat.card D) :
    ∀ d ∈ D, ∃ a ∈ A, ∃ b ∈ B, d = a * b := by
  have hpos : 0 < Nat.card ↥(A ⊓ B) := Nat.card_pos
  have h1 := card_setMul_mul_card_inf A B
  have h2 : Nat.card ((A : Set G) * (B : Set G)) = Nat.card D :=
    Nat.eq_of_mul_eq_mul_right hpos ((h1.trans hcard).trans (mul_comm _ _))
  have hsub : (A : Set G) * (B : Set G) ⊆ (D : Set G) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact D.mul_mem (hA ha) (hB hb)
  have heq : (A : Set G) * (B : Set G) = (D : Set G) := by
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact h2.ge
  intro d hd
  have : d ∈ (A : Set G) * (B : Set G) := heq ▸ hd
  obtain ⟨a, ha, b, hb, rfl⟩ := this
  exact ⟨a, ha, b, hb, rfl⟩

end CFSG.Quasithin.H13.GM22
