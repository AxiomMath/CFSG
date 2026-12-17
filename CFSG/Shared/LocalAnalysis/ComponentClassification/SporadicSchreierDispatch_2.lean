module

public import CFSG.LocalAnalysis.ComponentClassification.SporadicSchreierDispatch
import CFSG.Sporadic.Schreier.PairHePairs

namespace CFSG.ComponentClassification.CatalogSchreierCases
open CFSG.ComponentClassification.SporadicSchreierDispatch

public theorem sporadicSchreierCase_He : SporadicSchreierCase .He :=
  sporadicSchreierCase_of_outer Sporadic.Schreier.AT_He_Schreier.2.2

end CFSG.ComponentClassification.CatalogSchreierCases
