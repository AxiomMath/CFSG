module

public import Certificates.Kernel.Misc.OmegaSix.FinalO

public section

open CFSG.CGT.Foote82.CaseIIClassAux

namespace CertificateChecks.Batch919122

open CFSG.CGT.Foote82.CaseIIClassAux

end CertificateChecks.Batch919122

namespace Certificates

open CertificateChecks

open CFSG.CGT.Foote82.CaseIIClassAux in
theorem certificate919122 :
    (reflOrbitCheck () = true)
    ∧ (CFSG.CGT.Foote82.CaseIIClassAux.a6Check () = true)
    ∧ (a6CentCheck () = true) :=
  ⟨CFSG.KD.OmegaSix.reflOrbitCheck_ok, CFSG.KD.OmegaSix.a6Check_ok,
    CFSG.KD.OmegaSix.a6CentCheck_ok⟩

end Certificates
