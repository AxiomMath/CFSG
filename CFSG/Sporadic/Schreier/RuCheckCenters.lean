module

public import CFSG.Sporadic.Schreier.RuCheckCentersInputs
import Certificates.Kernel.SporSch.Ru.C2248P

public section

namespace CFSG.Sporadic.RuSchreier

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native

theorem ruCE_check :
    all2 1920 (rawLevels 1920 (ruField1920 0) (ruBaseArr 1920 ruCFaithfulBase))
      (fun g => !(allLt 7 fun i => ruComm1920 g (ruEF i)) ||
        siftA 1920 ruKLevels (ruBaseArr 1920 ruKBase) 0 g) = true :=
  CertificateChecks.KernelSporSch.RuCt.facts.2.2.1

theorem ruCJ_check :
    all2 1920 (rawLevels 1920 (ruField1920 0) (ruBaseArr 1920 ruCFaithfulBase))
      (fun g => !(allLt 6 fun j => ruComm1920 g (ruJF j)) ||
        siftA 1920 ruJLevels (ruBaseArr 1920 ruJBase) 0 g) = true :=
  CertificateChecks.KernelSporSch.RuCt.facts.2.2.2

end CFSG.Sporadic.RuSchreier
