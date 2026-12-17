module

public import CFSG.ClassicalInvolution.WeakCT.StandardPair
public import CFSG.ClassicalInvolution.WeakCT.Torus

namespace CFSG.ClassicalInvolution.WeakCT
open scoped MatrixGroups
variable {K : Type} [Field K]

public theorem rotSL_mul_torusHom_mul_inv (s : Kˣ) :
    rotSL * torusHom K s * rotSL⁻¹ = torusHom K s⁻¹ := by
  have h : ((rotSL * torusHom K s * rotSL⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) =
      ((torusHom K s⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, coe_rotSL_inv, coe_torusHom]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotSL, CFSG.ClassicalInvolution.Phan.rotMat, CFSG.ClassicalInvolution.Phan.rotMatInv,
        Matrix.mul_apply, Fin.sum_univ_two]
  exact Subtype.ext h

end CFSG.ClassicalInvolution.WeakCT
