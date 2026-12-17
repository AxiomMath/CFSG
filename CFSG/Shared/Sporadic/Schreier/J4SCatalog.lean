module

public import CFSG.LocalAnalysis.ComponentClassification.SporadicSchreierDispatch
import CFSG.Sporadic.Schreier.J4SCatalog

namespace CFSG.ComponentClassification.CatalogSchreierCases
open CFSG.ComponentClassification.SporadicSchreierDispatch

public theorem sporadicSchreierCase_J4 : SporadicSchreierCase .J4 :=
  sporadicSchreierCase_of_outer Sporadic.J4Schreier.outer_J4_isSolvable

end CFSG.ComponentClassification.CatalogSchreierCases
