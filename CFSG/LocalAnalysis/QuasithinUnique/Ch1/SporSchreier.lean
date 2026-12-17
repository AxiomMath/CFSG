module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A3NativeSchreierList
public import CFSG.Sporadic.Schreier.PairHePairs
public import CFSG.Sporadic.Schreier.RuModel
import CFSG.Shared.LocalAnalysis.ComponentClassification.SporadicSchreierDispatch_2
import CFSG.Shared.LocalAnalysis.ComponentClassification.SporadicSchreierDispatch_4

public section

namespace CFSG.QuasithinUnique.Vol2Native

open CFSG.ComponentClassification
open CFSG.ComponentClassification.SporadicSchreierDispatch (SporadicSchreierCase)

theorem schreierFactListCat_of_J4
    (hJ4 : SporadicSchreierCase .J4) : SchreierFactListCat :=
  schreierFactListCat_of_cases hJ4 CatalogSchreierCases.sporadicSchreierCase_He CatalogSchreierCases.sporadicSchreierCase_Ru

end CFSG.QuasithinUnique.Vol2Native
