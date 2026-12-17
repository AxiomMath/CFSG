module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.ShapeIICheck
import Certificates.Kernel.HN1408.ShIIGlue

namespace CFSG.KD.HN1408
open CFSG.EvenSporadicStandard.HNRecog
set_option maxRecDepth 400000

public theorem shapesIIOK_true : shapesIIOK = true := by
  unfold shapesIIOK
  simp only [shape3OK_true, shape5AOK_true, shape5BOK_true, shape5COK_true, shape7OK_true,
    Bool.and_self]

end CFSG.KD.HN1408
