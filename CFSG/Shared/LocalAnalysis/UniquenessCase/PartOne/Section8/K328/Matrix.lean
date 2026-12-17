module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328.Matrix
import CFSG.Mathlib.Data.Fin.VecNotation
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

public theorem k328r2p_blocks {F : Type} [Field F] {ω : F} (hω2 : ω ^ 2 ≠ ω)
    {z g : GL (Fin 3 ⊕ Fin 3) F}
    (hz : (z : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) =
      Matrix.diagonal (Sum.elim ![ω, ω, ω] ![ω ^ 2, ω ^ 2, ω ^ 2]))
    (hc : z * g = g * z) :
    (g : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) = Matrix.fromBlocks
      (g : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F).toBlocks₁₁ 0 0
      (g : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F).toBlocks₂₂ := by
  have hc' : (z : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) * g = g * z := by
    rw [← Units.val_mul, hc, Units.val_mul]
  have hne : ω - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hω2.symm
  have hne' : ω ^ 2 - ω ≠ 0 := sub_ne_zero.mpr hω2
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [Matrix.toBlocks₁₁]
  · have h1 := congrFun (congrFun hc' (Sum.inl i)) (Sum.inr j)
    rw [hz, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
    simp only [Sum.elim_inl, Sum.elim_inr, k328r2p_vec3] at h1
    have h2 : (ω - ω ^ 2) * (g : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F)
        (Sum.inl i) (Sum.inr j) = 0 := by linear_combination h1
    simp [(mul_eq_zero.mp h2).resolve_left hne]
  · have h1 := congrFun (congrFun hc' (Sum.inr i)) (Sum.inl j)
    rw [hz, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
    simp only [Sum.elim_inl, Sum.elim_inr, k328r2p_vec3] at h1
    have h2 : (ω ^ 2 - ω) * (g : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F)
        (Sum.inr i) (Sum.inl j) = 0 := by linear_combination h1
    simp [(mul_eq_zero.mp h2).resolve_left hne']
  · simp [Matrix.toBlocks₂₂]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
