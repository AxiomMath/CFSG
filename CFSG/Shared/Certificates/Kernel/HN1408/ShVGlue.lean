module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.ShapeVCheck
import Certificates.Kernel.HN1408.ShVGlue

namespace CFSG.KD.HN1408
open CFSG.EvenSporadicStandard.HNRecog
set_option maxRecDepth 400000

public theorem shapesVOK_true : shapesVOK = true := by
  unfold shapesVOK
  rw [shapeD5OK_true, shapeUOK_true, shapeA8OK_true]
  rfl

end CFSG.KD.HN1408
