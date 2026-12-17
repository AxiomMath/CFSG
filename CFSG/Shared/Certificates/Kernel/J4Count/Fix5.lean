module

public import CFSG.Sporadic.J4.QT2LocX0MainBase
import Certificates.Kernel.J4Count.Fix5

namespace CertificateChecks.KernelJ4Count.Five
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4.QT2
open CertificateChecks.KernelJ4Q
open scoped Classical
set_option maxRecDepth 400000

public theorem centralizer_fiveElt_eq' : Subgroup.centralizer ({fiveElt} : Set J) = X0Sub := by
  have : Finite J := KernelJ4Hub.finite_J
  refine (Subgroup.eq_of_le_of_card_ge (X0Sub_le_centralizer CertificateChecks.KernelJ4Q.matFacts) ?_).symm
  rw [card_X0Sub CertificateChecks.KernelJ4Q.matFacts]
  exact card_centralizer_fiveElt_le

end CertificateChecks.KernelJ4Count.Five
