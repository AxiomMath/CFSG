module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Vol2NativeBasicBase
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A134Final
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A3Native36
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A3Native38
import CFSG.Quasithin.Background.KnownMultTypes

namespace CFSG.Quasithin.H13.A7

public theorem a38ForSQTKCat_holds
    : QuasithinUnique.Vol2Native.A38ForSQTKCat :=
  QuasithinUnique.Vol2Native.a38ForSQTKCat_of_facts CFSG.Quasithin.mult2Fact
    QuasithinUnique.Vol2Native.a134SQTKFactCat QuasithinUnique.Vol2Native.a36CoreForSQTKCat_proved
    QuasithinUnique.Vol2Native.a37ForSQTKCat_proved

end CFSG.Quasithin.H13.A7
