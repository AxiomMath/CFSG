module

public import CFSG.Quasithin.H13.KG14726LSylow
public import CFSG.Quasithin.H13.KG14726COrd
public import CFSG.LieType.Simplicity.Classical
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.Quasithin.H13.KG14726

open Subgroup CFSG.Assembly.LowTwoRank

theorem kg115L2Input_holds : KG115L2Input := by
  intro f X _ hf h
  have : IsSimpleGroup X := (CFSG.LieType.Simplicity.fam_PSL_simplicity X 2 2 f h).2
  obtain ⟨-, K, _, _, hK, ⟨eT⟩⟩ := h
  have : CharP K 2 := CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic
    Nat.prime_two (by omega) hK
  have hc : center (Matrix.SpecialLinearGroup (Fin 2) K) = ⊥ := by
    rw [← CFSG.LocalAnalysis.ComponentInitial.LinearFlag.scalars_eq_center, scalars_two_eq_bot]
  let e : X ≃* Matrix.SpecialLinearGroup (Fin 2) K :=
    (eT.trans (projectiveSpecialLinearGroupEquivStatedProj 2 K).symm).trans
      ((QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot)
  have : Finite X := Finite.of_equiv _ e.symm.toEquiv
  refine kg115Excluded_of_involution ?_ fun t y ht hy => ?_
  · rw [Nat.card_congr e.toEquiv, card_specialLinearGroup_two, hK]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  · have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
    have htt : e t * e t = 1 := by rw [← map_mul, ← pow_two, ht2, map_one]
    have ht1 : e t ≠ 1 := by
      intro h1
      rw [MulEquiv.map_eq_one_iff] at h1
      rw [h1, orderOf_one] at ht
      exact absurd ht (by norm_num)
    have hyy := sl2_mul_self_of_comm (y := e y) htt ht1
      (by rw [← map_mul, ← map_mul, hy])
    rw [← map_mul, MulEquiv.map_eq_one_iff, ← pow_two] at hyy
    intro h3
    have := orderOf_dvd_of_pow_eq_one hyy
    rw [h3] at this
    exact absurd this (by norm_num)

end CFSG.Quasithin.H13.KG14726

end
