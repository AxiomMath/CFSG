module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.Basic

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecO1b

variable {K : Type} [Field K]

variable {G : Type} [Group G]

theorem relIndex_le_two_of_mul_mem {A H : Subgroup G}
    (h : ∀ a ∈ A, ∀ b ∈ A, a ∉ H → b ∉ H → a * b ∈ H) : H.relIndex A ≤ 2 := by
  by_cases hAH : A ≤ H
  · rw [Subgroup.relIndex_eq_one.mpr hAH]
    norm_num
  · obtain ⟨a₀, ha₀A, ha₀H⟩ := Set.not_subset.mp hAH
    let φ : Bool → ↥A ⧸ H.subgroupOf A := fun b =>
      bif b then QuotientGroup.mk ⟨a₀, ha₀A⟩ else QuotientGroup.mk 1
    have hφ : Function.Surjective φ := by
      intro x
      induction x using QuotientGroup.induction_on with
      | H a =>
        by_cases haH : (a : G) ∈ H
        · refine ⟨false, QuotientGroup.eq.mpr ?_⟩
          rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one,
            inv_one, one_mul]
          exact haH
        · refine ⟨true, QuotientGroup.eq.mpr ?_⟩
          rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
          have hinv : a₀⁻¹ ∉ H := fun hi => ha₀H (by simpa using H.inv_mem hi)
          exact h _ (A.inv_mem ha₀A) _ a.2 hinv haH
    have := Nat.card_le_card_of_surjective φ hφ
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
    rw [Subgroup.relIndex, Subgroup.index]
    exact this

theorem card_le_half {R : Type} [AddGroup R] [Finite R] {S : AddSubgroup R} (hS : S ≠ ⊤) :
    2 * Nat.card S ≤ Nat.card R := by
  have h1 := AddSubgroup.card_mul_index S
  have h2 : S.index ≠ 1 := fun h => hS (AddSubgroup.index_eq_one.mp h)
  have h3 : S.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have h4 : 2 ≤ S.index := by omega
  rw [← h1]
  calc 2 * Nat.card S ≤ S.index * Nat.card S := Nat.mul_le_mul_right _ h4
    _ = Nat.card S * S.index := mul_comm _ _

end CFSG.Quasithin.Vol2.Ch11.SecO1b
