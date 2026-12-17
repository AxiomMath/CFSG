module

public import CFSG.LocalAnalysis.StandardType.GGHalfFiveRes
import CFSG.Mathlib.Data.Fin.SuccPred

public section

namespace CFSG.StandardType.GGHalf

open CFSG.LieType.Universal.SpecialLinear Matrix

theorem det_low5 : (!![1, 0, 0; 0, 0, 1; 0, 1, f4Omega] : Matrix (Fin 3) (Fin 3) F4).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [CharTwo.neg_eq]

theorem det_up5 : (!![0, 1, 0; 1, f4Omega, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) F4).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [CharTwo.neg_eq]

@[expose] noncomputable def low5 : SpecialLinearGroup (Fin 3) F4 :=
  ⟨!![1, 0, 0; 0, 0, 1; 0, 1, f4Omega], det_low5⟩

@[expose] noncomputable def up5 : SpecialLinearGroup (Fin 3) F4 :=
  ⟨!![0, 1, 0; 1, f4Omega, 0; 0, 0, 1], det_up5⟩

theorem trace_low5 : Matrix.trace (low5 : Matrix (Fin 3) (Fin 3) F4) = f4Omega ^ 2 := by
  change Matrix.trace (!![1, 0, 0; 0, 0, 1; 0, 1, f4Omega] : Matrix (Fin 3) (Fin 3) F4) =
    f4Omega ^ 2
  rw [Matrix.trace_fin_three]
  simp
  rw [f4Omega_sq_eq]
  ring

theorem trace_up5 : Matrix.trace (up5 : Matrix (Fin 3) (Fin 3) F4) = f4Omega ^ 2 := by
  change Matrix.trace (!![0, 1, 0; 1, f4Omega, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) F4) =
    f4Omega ^ 2
  rw [Matrix.trace_fin_three]
  simp
  rw [f4Omega_sq_eq]

theorem trace_low5_inv :
    Matrix.trace ((low5⁻¹ : SpecialLinearGroup (Fin 3) F4) : Matrix (Fin 3) (Fin 3) F4) =
      f4Omega ^ 2 := by
  rw [Matrix.SpecialLinearGroup.coe_inv]
  change Matrix.trace
    (Matrix.adjugate (!![1, 0, 0; 0, 0, 1; 0, 1, f4Omega] : Matrix (Fin 3) (Fin 3) F4)) =
      f4Omega ^ 2
  rw [Matrix.adjugate_fin_three]
  rw [Matrix.trace_fin_three]
  simp [CharTwo.neg_eq]
  rw [f4Omega_sq_eq]
  ring

theorem trace_up5_inv :
    Matrix.trace ((up5⁻¹ : SpecialLinearGroup (Fin 3) F4) : Matrix (Fin 3) (Fin 3) F4) =
      f4Omega ^ 2 := by
  rw [Matrix.SpecialLinearGroup.coe_inv]
  change Matrix.trace
    (Matrix.adjugate (!![0, 1, 0; 1, f4Omega, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) F4)) =
      f4Omega ^ 2
  rw [Matrix.adjugate_fin_three]
  rw [Matrix.trace_fin_three]
  simp [CharTwo.neg_eq]
  rw [f4Omega_sq_eq]

private noncomputable def S5t : SpecialLinearGroup (Fin 2) F4 :=
  ⟨!![0, 1; 1, f4Omega], by rw [Matrix.det_fin_two]; simp [CharTwo.neg_eq]⟩

private noncomputable def J4 : Matrix (Fin 4) (Fin 4) F2 :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 1; 0, 1, 1, 1]

private theorem resMat2_S5t : resMat 2 (↑S5t) = J4 := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [J4, S5t, f4Eps_omega, resMat_apply_fin (n := 2),
      finProdFinEquiv_symm_apply (m := 2) (n := 2), Fin.divNat, Fin.modNat]

theorem levi_agree_s5 :
    ∃ j : SpecialLinearGroup (Fin (3 + 1)) F2,
      slLower2Hom 3 j = resSL 3 low5 ∧ slUpper2Hom 3 j = resSL 3 up5 := by
  refine ⟨resSL 2 S5t, ?_, ?_⟩
  · apply Subtype.ext
    change slLowerBlockMat 5 F2 (slLowerBlockMat 4 F2 (resMat 2 (↑S5t))) = resMat 3 (↑low5)
    rw [resMat2_S5t]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [slLowerBlockMat_apply_eq, J4, low5, f4Eps_omega, resMat_apply_fin (n := 3),
        finProdFinEquiv_symm_apply (m := 3) (n := 2), Fin.divNat, Fin.modNat]
  · apply Subtype.ext
    change slUpperBlockMat 5 F2 (slUpperBlockMat 4 F2 (resMat 2 (↑S5t))) = resMat 3 (↑up5)
    rw [resMat2_S5t]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [slUpperBlockMat_apply_eq, J4, up5, f4Eps_omega, resMat_apply_fin (n := 3),
        finProdFinEquiv_symm_apply (m := 3) (n := 2), Fin.divNat, Fin.modNat,
        castPred6_2, castPred6_3, castPred6_4,
        castPred5_2, castPred5_3]

end CFSG.StandardType.GGHalf

end
