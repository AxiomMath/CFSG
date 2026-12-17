module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Lemma115Families
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Lemma115EvenUnitary
import CFSG.Sporadic.Schreier.TitsQTInner

namespace CFSG.Quasithin.H13.KG68
open CFSG.QuasithinUnique

public theorem evenLieAutInner_holds :
    Ch1.EvenLieAutInner :=
  Ch1.evenLieAutInner_of_tits fun X _ _ h =>
    CFSG.Sporadic.Schreier.TitsQT.tits_model_sylowCentralizingAutInner X h

end CFSG.Quasithin.H13.KG68
