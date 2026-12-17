module

public import CFSG.CGT.L5R.R3Main
import Certificates.Kernel.M24L2.R3

public section

namespace CFSG.CGT.L5R

theorem r3FactsL_of_certificate : R3.R3FactsL :=
  ⟨CertificateChecks.KernelM24L2.r3_facts.1, CertificateChecks.KernelM24L2.r3_facts.2⟩

theorem r3StatementL :
    R3StatementL :=
  R3.r3StatementL_of_facts r3FactsL_of_certificate

end CFSG.CGT.L5R
