module

public import CFSG.LocalAnalysis.ComponentClassification.HarrisLitKGField
public import CFSG.Sporadic.Schreier.MathieuOddCoreCentral

namespace CFSG.ComponentClassification.HarrisLit.Hin

public theorem fixSub_eq_fixedPoints {Y : Type} [Group Y] (α : MulAut Y) :
    Sporadic.Schreier.fixSub α = fixedPoints α := by
  ext y
  rfl

end CFSG.ComponentClassification.HarrisLit.Hin
