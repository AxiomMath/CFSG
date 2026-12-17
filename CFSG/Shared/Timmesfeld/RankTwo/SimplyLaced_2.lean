module

public import CFSG.LieType.Chevalley.RankOneGaussian
public import CFSG.Timmesfeld.RankTwo.SimplyLaced

namespace CFSG.LocalAnalysis.GLTheoremA.T173O.TwFace
open CFSG.LieType.Chevalley
variable {F : Type} [Field F]

public lemma tv_eq_uSL (c : F) :
    CFSG.Timmesfeld.tv (n := 2) 0 1 c = uSL c := by
  rw [CFSG.Timmesfeld.tv_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.transvection_coe, coe_uSL]

end CFSG.LocalAnalysis.GLTheoremA.T173O.TwFace

namespace CFSG.LocalAnalysis.GLTheoremA.T173O.TwFace
open CFSG.LieType.Chevalley
variable {F : Type} [Field F]

public lemma tv_eq_vSL (c : F) :
    CFSG.Timmesfeld.tv (n := 2) 1 0 c = vSL c := by
  rw [CFSG.Timmesfeld.tv_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.transvection_coe, coe_vSL]

end CFSG.LocalAnalysis.GLTheoremA.T173O.TwFace
