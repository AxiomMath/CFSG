module

public import CFSG.LocalAnalysis.ComponentClassification.SporadicSchreierDispatch
import CFSG.Sporadic.Schreier.RuModel

namespace CFSG.ComponentClassification.CatalogSchreierCases
open CFSG.Blueprint
open CFSG.ComponentClassification.SporadicSchreierDispatch

public theorem sporadicSchreierCase_Ru : SporadicSchreierCase .Ru :=
  sporadicSchreierCase_of_outer Sporadic.RuSchreier.AT_Ru_model_Schreier.{0}.1

end CFSG.ComponentClassification.CatalogSchreierCases
