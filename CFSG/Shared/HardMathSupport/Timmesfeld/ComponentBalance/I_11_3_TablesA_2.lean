module

public import CFSG.LieType.Chevalley.RankOneGaussian
import CFSG.HardMathSupport.Timmesfeld.ComponentBalance.I_11_3_TablesA

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.LieType.Chevalley
open Matrix
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]

public theorem sl2_upper_conj {X : SL2 K} (hX : (X : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) (c : K) :
    X * uSL c * X⁻¹ = uSL ((X : Matrix (Fin 2) (Fin 2) K) 0 0 ^ 2 * c) := by
  rw [mul_inv_eq_iff_eq_mul]
  have hdet := det_SL2 X
  rw [hX] at hdet
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_uSL, hX]
  · linear_combination (-(c * (X : Matrix (Fin 2) (Fin 2) K) 0 0)) * hdet

end CFSG.LocalAnalysis.GLTheoremA
