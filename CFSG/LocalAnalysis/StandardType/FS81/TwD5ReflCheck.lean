module

public import CFSG.LocalAnalysis.StandardType.FS81.TwD5ReflMat
import Certificates.Kernel.TwD5ReflK.All
import Certificates.Kernel.TwD5ReflK.Fix

public section

namespace CFSG.StandardType.FrameRoute.FS81

theorem t5ThmA_holds :
    T5ThmA :=
  t5ThmA_of_refl KD.TwD5RFix.t5ReflFix_of_checks KD.TwD5RAll.t5ReflAll_of_checks

end CFSG.StandardType.FrameRoute.FS81

end
