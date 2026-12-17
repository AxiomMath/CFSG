module

public import CFSG.Sporadic.Presentation.Fi24PrimeInputs
import Certificates.Kernel.Fi24.Bridge

public section

namespace CFSG.Sporadic.Presentation.Fi24Prime

theorem finite_card_le :
    Finite TauCeti.SporadicName.Fi24Prime.Group ∧
    Nat.card TauCeti.SporadicName.Fi24Prime.Group ≤ 7531234255143970327756800 :=
  ⟨CertificateChecks.KernelFi24.fi24Prime.1, CertificateChecks.KernelFi24.fi24Prime.2.trans (by norm_num)⟩

end CFSG.Sporadic.Presentation.Fi24Prime
