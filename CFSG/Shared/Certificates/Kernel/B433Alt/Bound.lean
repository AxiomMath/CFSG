module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import CFSG.Sporadic.Bridge.BPresentation
import Certificates.Kernel.B433Alt.Bound

namespace CFSG.Sporadic.Bridge.B

public theorem finite_card_le :
    Finite TauCeti.SporadicName.B.Group ∧
    Nat.card TauCeti.SporadicName.B.Group ≤ 4154781481226426191177580544000000 :=
  finite_card_le_of_B433 CertificateChecks.KernelB433.B433_finite_card_le.1 CertificateChecks.KernelB433.B433_finite_card_le.2

end CFSG.Sporadic.Bridge.B
