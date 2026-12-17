module

import Certificates.Kernel.GMS78.Coset.Cards102
public import Certificates.Data.GMS78RuPi7Data

public section

namespace CFSG.ComponentClassification.GMS78.RuPi7

open CFSG.CosetTable

abbrev Pi7 : Type := PG 7 pi7Rels

theorem card_pi7_le :
    Finite Pi7 ∧ Nat.card Pi7 ≤ 145926144000 :=
  CertificateChecks.KernelGMS78.Coset.card_pi7

end CFSG.ComponentClassification.GMS78.RuPi7
