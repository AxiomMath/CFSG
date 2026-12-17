module

public import CFSG.Sporadic.Bridge.McLSurj
public import Certificates.Certificate9125
import Certificates.Kernel.McL.Bridge

public section

namespace CFSG.Sporadic.Presentation.McL

end CFSG.Sporadic.Presentation.McL

namespace CFSG.Sporadic.Bridge.McL

theorem nonempty_mulEquiv :
    Nonempty (Blueprint.NativeSporadic.McL ≃* TauCeti.SporadicName.McL.Group) :=
  nonempty_mulEquiv_of_card_le CertificateChecks.KernelMcL.mcl.1
    CertificateChecks.KernelMcL.mcl.2

end CFSG.Sporadic.Bridge.McL
