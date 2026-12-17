module

public import Certificates.Kernel.Misc.OmegaSix.FinalC

public section

open CFSG.CGT.Foote82.CaseIIClassAux

namespace CertificateChecks.Batch919121

open CFSG.CGT.Foote82.CaseIIClassAux

end CertificateChecks.Batch919121

namespace Certificates

open CertificateChecks

open CFSG.CGT.Foote82.CaseIIClassAux in
theorem certificate919121 :
    (omClassCheck () = true)
    ∧ (centCountCheck () = true) :=
  ⟨CFSG.KD.OmegaSix.omClassCheck_ok, CFSG.KD.OmegaSix.centCountCheck_ok⟩

end Certificates
