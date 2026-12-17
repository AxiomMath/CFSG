module

public import CFSG.LocalAnalysis.AGL81I.Section3.ThreeTenCase5
import Certificates.Kernel.Sp43K.GlueSyl
public import CFSG.LocalAnalysis.AGL81I.Section3.Sp43.Gen

public section

namespace CFSG.LocalAnalysis.AGL81I.Section3


theorem threeTenCase5Sp4_holds : ThreeTenCase5Sp4 :=
  threeTenCase5Sp4_of_generation fun W hW => KD.Sp43K.sp43_facts.2 W hW

end CFSG.LocalAnalysis.AGL81I.Section3
