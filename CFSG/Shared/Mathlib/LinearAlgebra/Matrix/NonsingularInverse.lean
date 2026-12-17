module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace CFSG.OddStandard.SmallF3.Omega
open Matrix

public lemma sec12S8Mod_tora_coe_inv {K : Type} [Field K]
    (x : SpecialLinearGroup (Fin 2) K) :
    ((x⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      (x : Matrix (Fin 2) (Fin 2) K)⁻¹ := by
  rw [SpecialLinearGroup.coe_inv]
  symm
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_adjugate, SpecialLinearGroup.det_coe, one_smul]

end CFSG.OddStandard.SmallF3.Omega
