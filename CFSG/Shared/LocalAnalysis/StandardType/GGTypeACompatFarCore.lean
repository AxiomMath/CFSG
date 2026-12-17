module

public import CFSG.LocalAnalysis.StandardType.GGInnerDiagBridgeTypeA
public import CFSG.LocalAnalysis.StandardType.GGTypeACompatFarCore

namespace CFSG.StandardType
open Matrix

public theorem ggDiagConj_eq_conjSL_diagGL {F : Type} [Field F] {m : ℕ} (h : Fin (m + 1) → Fˣ)
    (s : SpecialLinearGroup (Fin (m + 1)) F) :
    ggDiagConj h s = InnerDiagA.conjSL (InnerDiagA.diagGL h) s := by
  apply Subtype.ext
  rw [coe_ggDiagConj, InnerDiagA.coe_conjSL, InnerDiagA.coe_diagGL, InnerDiagA.coe_diagGL_inv]

end CFSG.StandardType
