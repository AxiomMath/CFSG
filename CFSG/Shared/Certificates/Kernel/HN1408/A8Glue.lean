module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3Model.A8LabelCheck
import Certificates.Kernel.HN1408.A8Glue

namespace CFSG.KD.HN1408
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.Prim
open CFSG.KS.MulH
open CFSG.EvenSporadicStandard.HNRecog
open CFSG.EvenSporadicStandard.HNRecog.Section3Model
open CFSG.Sporadic.Th.Native
set_option maxRecDepth 400000

public theorem a8LabelOK_true : a8LabelOK = true := by
  have lX : lettersOK a8WX = true := lettersOK_specWord a8_hlk a8SX
  have lY : lettersOK a8WY = true := lettersOK_specWord a8_hlk a8SY
  have eX : WK a8WX = specK (classb.centGens.map WK) a8SX := WK_specWord a8_hlk a8SX
  have eY : WK a8WY = specK (classb.centGens.map WK) a8SY := WK_specWord a8_hlk a8SY
  have lZ : lettersOK wordZ = true := by decide
  have lZR : lettersOK a8WZ.reverse = true := by decide
  have cU : Cn a8U := cn_specK a8_hlk a8SU
  obtain ⟨i1, i2, i3, -⟩ := a8_inv
  unfold a8LabelOK
  rw [gensOK_true, wordOK_of lX, wordOK_of lY, wordOK_of a8_lU, (tabW_eq lX).1, (tabW_eq lY).1,
    (tabW_eq a8_lU).1, (tabW_eq lZ).1, eX, eY, a8_eU,
    commEq_of (A := a8U) (cn_specK a8_hlk a8SX) (cn_specK a8_hlk a8SY)
      (cn_specK a8_hlr a8SX.reverse) (cn_specK a8_hlr a8SY.reverse) cU i1 i2 a8kComm,
    conjEqOK_of (Z := a8U) (by decide) (cn_WK lZR) i3 (cn_WK lZ) cU a8kConj, a8_orbRow]
  rfl

end CFSG.KD.HN1408
