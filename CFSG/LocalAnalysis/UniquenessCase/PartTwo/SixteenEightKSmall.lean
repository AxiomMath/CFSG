module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenEightF8Small
import CFSG.GroupTheory.WeirSylow.OrthogonalOrders
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open CFSG.ClassicalGroups.Orthogonal
open scoped commutatorElement
open CFSG.LieType.Universal.Spin (quadPlus quadMinus coe_quadPlus coe_quadMinus)

variable {K : Type} [Field K] [Finite K]

private theorem s16k_comm_statedOmegaMinus_one_four {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 4) {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    ∀ x ∈ StatedOmega (StatedQuadMinus 1 K b c), ∀ y ∈ StatedOmega (StatedQuadMinus 1 K b c),
      x * y = y * x := by
  refine s16g_comm_statedOmega_of_card (coe_quadMinus 1 K b c) (by norm_num : Nat.Prime 5)
    (Or.inl rfl) ?_
  have h : (Nat.card ↥(TauCeti.QuadraticMap.orthogonalGroup (quadMinus 1 K b c)) : ℤ) =
      2 * (Nat.card K : ℤ) ^ (0 * (0 + 1)) * ((Nat.card K : ℤ) ^ (0 + 1) + 1) *
        ∏ i ∈ Finset.Icc 1 0, (((Nat.card K : ℤ) ^ 2) ^ i - 1) :=
    GroupTheory.WeirSylow.natCard_orthogonalGroup_quadMinus hirr 0
  have h2 : (Nat.card ↥(TauCeti.QuadraticMap.orthogonalGroup (quadMinus 1 K b c)) : ℤ) =
      2 * 5 ^ 1 := by
    rw [h, hK]
    simp
  exact_mod_cast h2

private theorem s16k_comm_statedOmegaPlus_one_four {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 4) :
    ∀ x ∈ StatedOmega (StatedQuadPlus 1 K), ∀ y ∈ StatedOmega (StatedQuadPlus 1 K),
      x * y = y * x := by
  refine s16g_comm_statedOmega_of_card (coe_quadPlus 1 K) Nat.prime_three (Or.inl rfl) ?_
  have h : (Nat.card ↥(TauCeti.QuadraticMap.orthogonalGroup (quadPlus 1 K)) : ℤ) =
      2 * (Nat.card K : ℤ) ^ (0 * (0 + 1)) * ((Nat.card K : ℤ) ^ (0 + 1) - 1) *
        ∏ i ∈ Finset.Icc 1 0, (((Nat.card K : ℤ) ^ 2) ^ i - 1) :=
    GroupTheory.WeirSylow.natCard_orthogonalGroup_quadPlus (K := K) 0
  have h2 : (Nat.card ↥(TauCeti.QuadraticMap.orthogonalGroup (quadPlus 1 K)) : ℤ) =
      2 * 3 ^ 1 := by
    rw [h, hK]
    simp
  exact_mod_cast h2

theorem s16k_comm_statedOmegaPlus_of_le_one_four (hK : Nat.card K = 4) {m : ℕ} (hm : m ≤ 1) :
    ∀ x ∈ StatedOmega (StatedQuadPlus m K), ∀ y ∈ StatedOmega (StatedQuadPlus m K),
      x * y = y * x := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
  · intro x _ y _
    exact s16g_mul_comm_of_card_le_one (by simp) x y
  · exact s16k_comm_statedOmegaPlus_one_four hK

theorem s16k_comm_statedOmegaMinus_of_le_one_four (hK : Nat.card K = 4) {b c : K}
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) {m : ℕ} (hm : m ≤ 1) :
    ∀ x ∈ StatedOmega (StatedQuadMinus m K b c), ∀ y ∈ StatedOmega (StatedQuadMinus m K b c),
      x * y = y * x := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
  · exact s16k_comm_statedOmegaMinus_one_four hK hirr
  · exact s16k_comm_statedOmegaMinus_one_four hK hirr

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
