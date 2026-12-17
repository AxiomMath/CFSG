module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Lemma115List
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.InnerCoverTop
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporAutMain
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.TitsCoverMain
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1J4OutFinal
import CFSG.LocalAnalysis.QuasithinUnique.K1.ExceptionalCatTitsProof

namespace CFSG.QuasithinUnique

public theorem list115_proved
    : Lemma115_3_List :=
  lemma115_3_List_of_rest_inputs' K1.titsSylowCentralizingAutInner
    (Ch1.sporadicRestAutInner_of_J4OutOdd Setup.X1.j4OuterOdd) Ch1.titsTwoCoverTrivial

end CFSG.QuasithinUnique
