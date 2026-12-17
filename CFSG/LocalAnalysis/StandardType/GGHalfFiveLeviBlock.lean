module

public import CFSG.LocalAnalysis.StandardType.GGHalfFiveCommutant
public import CFSG.Adapters.SpecialLinearPerfect
import CFSG.Mathlib.Data.Fin.SuccPred

public section

namespace CFSG.StandardType.GGHalf

open CFSG.LieType.Universal.SpecialLinear Matrix

private theorem resMat_slLowerBlockMat_three (A : Matrix (Fin 2) (Fin 2) F4) :
    slLowerBlockMat 5 F2 (slLowerBlockMat 4 F2 (resMat 2 A)) =
      resMat 3 (slLowerBlockMat 2 F4 A) := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [slLowerBlockMat_apply_eq, resMat_apply_fin (n := 2), resMat_apply_fin (n := 3),
      finProdFinEquiv_symm_apply (m := 2) (n := 2), finProdFinEquiv_symm_apply (m := 3) (n := 2),
      Fin.divNat, Fin.modNat]

private theorem resMat_slUpperBlockMat_three (A : Matrix (Fin 2) (Fin 2) F4) :
    slUpperBlockMat 5 F2 (slUpperBlockMat 4 F2 (resMat 2 A)) =
      resMat 3 (slUpperBlockMat 2 F4 A) := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [slUpperBlockMat_apply_eq, resMat_apply_fin (n := 2), resMat_apply_fin (n := 3),
      finProdFinEquiv_symm_apply (m := 2) (n := 2), finProdFinEquiv_symm_apply (m := 3) (n := 2),
      Fin.divNat, Fin.modNat,
      castPred6_2, castPred6_3, castPred6_4,
      castPred5_2, castPred5_3]

private theorem slLower2Hom_resSL (S : SpecialLinearGroup (Fin 2) F4) :
    slLower2Hom 3 (resSL 2 S) = resSL 3 (slLowerBlockHom 2 F4 S) := by
  apply Subtype.ext
  change slLowerBlockMat 5 F2 (slLowerBlockMat 4 F2 (resMat 2 (S : Matrix (Fin 2) (Fin 2) F4))) =
    resMat 3 (slLowerBlockMat 2 F4 (S : Matrix (Fin 2) (Fin 2) F4))
  exact resMat_slLowerBlockMat_three (S : Matrix (Fin 2) (Fin 2) F4)

private theorem slUpper2Hom_resSL (S : SpecialLinearGroup (Fin 2) F4) :
    slUpper2Hom 3 (resSL 2 S) = resSL 3 (slUpperBlockHom 2 F4 S) := by
  apply Subtype.ext
  change slUpperBlockMat 5 F2 (slUpperBlockMat 4 F2 (resMat 2 (S : Matrix (Fin 2) (Fin 2) F4))) =
    resMat 3 (slUpperBlockMat 2 F4 (S : Matrix (Fin 2) (Fin 2) F4))
  exact resMat_slUpperBlockMat_three (S : Matrix (Fin 2) (Fin 2) F4)

private noncomputable def f4OrderThree : SpecialLinearGroup (Fin 2) F4 :=
  ⟨!![1, 1; 1, 0], by rw [Matrix.det_fin_two]; simp [CharTwo.neg_eq]⟩

private theorem f4OrderThree_pow_three : f4OrderThree ^ 3 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one,
    show ((f4OrderThree : SpecialLinearGroup (Fin 2) F4) : Matrix (Fin 2) (Fin 2) F4) =
      (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F4) from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ, CharTwo.add_self_eq_zero]

private theorem f4OrderThree_ne_one : f4OrderThree ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  rw [Matrix.SpecialLinearGroup.coe_one,
    show ((f4OrderThree : SpecialLinearGroup (Fin 2) F4) : Matrix (Fin 2) (Fin 2) F4) =
      (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F4) from rfl] at h01
  simp at h01

private theorem four_le_natCard_F4 : 4 ≤ Nat.card F4 := by
  rw [GaloisField.card 2 2 (by norm_num)]
  norm_num

theorem exists_levi_perfect :
    ∃ P : Subgroup (SpecialLinearGroup (Fin (3 + 1)) F2), ⁅P, P⁆ = P ∧
      (∃ g ∈ P, g ≠ 1 ∧ g ^ 3 = 1) ∧
      P.map (slLower2Hom 3) ≤ sl3four ∧ P.map (slUpper2Hom 3) ≤ sl3four := by
  refine ⟨(resSL 2).range, ?_, ?_, ?_, ?_⟩
  · have : Group.IsPerfect (SpecialLinearGroup (Fin 2) F4) :=
      CFSG.ClassicalModels.specialLinear_isPerfect_two_of_four_le_card F4 four_le_natCard_F4
    have : Group.IsPerfect ↥(resSL 2).range := Group.IsPerfect.range (resSL 2)
    exact Subgroup.commutator_eq_self
  · refine ⟨resSL 2 f4OrderThree, MonoidHom.mem_range.mpr ⟨f4OrderThree, rfl⟩, ?_, ?_⟩
    · intro h
      exact f4OrderThree_ne_one (resSL_injective 2 (by rw [h, map_one]))
    · rw [← map_pow, f4OrderThree_pow_three, map_one]
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.mp hy
    obtain ⟨S, rfl⟩ := MonoidHom.mem_range.mp hp
    rw [slLower2Hom_resSL]
    exact MonoidHom.mem_range.mpr ⟨slLowerBlockHom 2 F4 S, rfl⟩
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.mp hy
    obtain ⟨S, rfl⟩ := MonoidHom.mem_range.mp hp
    rw [slUpper2Hom_resSL]
    exact MonoidHom.mem_range.mpr ⟨slUpperBlockHom 2 F4 S, rfl⟩

end CFSG.StandardType.GGHalf

end
