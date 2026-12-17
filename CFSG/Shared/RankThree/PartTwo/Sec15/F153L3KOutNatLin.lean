module

public import CFSG.RankThree.PartTwo.Sec15.F153L3KOutNatLin
import CFSG.RankThree.PartTwo.Sec15.F153L3KOutNatFour

namespace CFSG.RankThree.PartTwo.Sec15.F153L3K.Out.NatCore

public theorem tvM_sq {F : Type} [Field F] [CharP F 2] {φ v : Fin 3 → F} (h : φ ⬝ᵥ v = 0) :
    NatI.tvM φ v * NatI.tvM φ v = 1 := by
  have h2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  refine NatE.matrix_eq_of_mulVec_aux (fun u => ?_)
  rw [← Matrix.mulVec_mulVec, NatI.tvM_mulVec, NatI.tvM_mulVec, Matrix.one_mulVec]
  rw [dotProduct_add, dotProduct_smul, h, smul_zero, add_zero, add_assoc, ← add_smul]
  have : (φ ⬝ᵥ u + φ ⬝ᵥ u : F) = 0 := by
    calc (φ ⬝ᵥ u + φ ⬝ᵥ u : F) = 2 * (φ ⬝ᵥ u) := by ring
      _ = 0 := by rw [h2, zero_mul]
  rw [this, zero_smul, add_zero]

end CFSG.RankThree.PartTwo.Sec15.F153L3K.Out.NatCore
