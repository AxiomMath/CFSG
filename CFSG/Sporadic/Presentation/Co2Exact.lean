module

public import CFSG.Sporadic.Presentation.Co2
public import CFSG.Sporadic.Bridge.Co2Surj
import Certificates.Kernel.Co2.Bridge

public section

namespace CFSG.Sporadic.Bridge.Co2

theorem nonempty_mulEquiv :
    Nonempty (Blueprint.NativeSporadic.Co2 ≃* TauCeti.SporadicName.Co2.Group) :=
  nonempty_mulEquiv_of_card_le CertificateChecks.KernelCo2.co2.1
    CertificateChecks.KernelCo2.co2.2

end CFSG.Sporadic.Bridge.Co2
