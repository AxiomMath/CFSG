module

public import Certificates.Certificate8078
import CFSG.Shared.Certificates.Kernel.D4.Card8078

public section

namespace CFSG.Quasithin

theorem card_quasithinTrialityD4Two :
    Nat.card CFSG.Open.quasithinTrialityD4Two = 211341312 := by
  rw [card_quasithinTrialityD4Two_eq]
  exact CertificateChecks.KernelD4.card8078

end CFSG.Quasithin
