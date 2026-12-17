module

public import CFSG.LocalAnalysis.ComponentClassification.SporadicSchreierDispatch
import CFSG.Sporadic.Schreier.PairHSPairs

namespace CFSG.ComponentClassification.CatalogSchreierCases
open CFSG.Blueprint
open CFSG.ComponentClassification.SporadicSchreierDispatch

public theorem sporadicSchreierCase_HS : SporadicSchreierCase .HS :=
  sporadicSchreierCase_of_outer Sporadic.Schreier.AT_HS_Schreier.2

end CFSG.ComponentClassification.CatalogSchreierCases
