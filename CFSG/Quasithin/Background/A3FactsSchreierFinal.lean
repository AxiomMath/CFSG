module

public import CFSG.Quasithin.Background.A3FactsSchreierNative
public import CFSG.Sporadic.Schreier.PairHePairs
public import CFSG.Sporadic.Schreier.J4SCatalog
import CFSG.Shared.LocalAnalysis.ComponentClassification.SporadicSchreierDispatch_2
import CFSG.Shared.Sporadic.Schreier.J4SCatalog

public section

namespace CFSG.Quasithin.A3Facts

open CFSG.ComponentClassification.SporadicSchreierDispatch (SporadicSchreierCase
  sporadicSchreierCase_of_outer)

theorem schreierSQTK
    : SchreierSQTK :=
  schreierSQTK_of_J4_He ComponentClassification.CatalogSchreierCases.sporadicSchreierCase_J4 ComponentClassification.CatalogSchreierCases.sporadicSchreierCase_He

end CFSG.Quasithin.A3Facts
