module

import Certificates.Kernel.B433Alt.Bound
public import CFSG.YGroups.Y433.TwoCentral

public section

namespace CFSG.YGroups

theorem Q343_finite_card_le :
    Finite Q343 ∧ Nat.card Q343 ≤ Q343N :=
  Q343_bound_of_B433 ⟨CertificateChecks.KernelB433.B433_finite_card_le.1, CertificateChecks.KernelB433.B433_finite_card_le.2.trans (by unfold Q343N; norm_num)⟩

end CFSG.YGroups
