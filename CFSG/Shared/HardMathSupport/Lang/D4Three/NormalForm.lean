module

public import CFSG.HardMathSupport.Lang.D4Three.NormalForm
public import CFSG.LieType.Chevalley.CoordinateFieldBaseChange
import CFSG.LieType.Chevalley.GraphFixedF4GroupRestriction

namespace CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3.GraphCorrespondence
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.HardMathSupport.Lang.D4Three
set_option linter.unusedSectionVars false

public theorem baseChangeGL_d4P {K L : Type} [Field K] [Field L] (ι : K →+* L) :
    baseChangeGL ι (d4P K) = d4P L := baseChangeGL_diagramMap ι TwistTag.D4

end CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3.GraphCorrespondence
