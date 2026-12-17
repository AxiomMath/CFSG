module

public import Certificates.Kernel.Misc.OmegaSix.FinalE

public section

open CFSG.CGT.Foote82.OmegaSix

namespace CertificateChecks.Batch919001

open CFSG.CGT.Foote82.OmegaSix

end CertificateChecks.Batch919001

namespace Certificates

open CertificateChecks

open CFSG.CGT.Foote82.OmegaSix in
theorem certificate919001 :
    (involCheck () = true)
    ∧ (isomCheck () = true)
    ∧ (CFSG.CGT.Foote82.OmegaSix.commCheck () = true)
    ∧ (CFSG.CGT.Foote82.OmegaSix.enumCheck () = true)
    ∧ (relCheck () = true) :=
  ⟨CFSG.KD.OmegaSix.involCheck_ok, CFSG.KD.OmegaSix.isomCheck_ok, CFSG.KD.OmegaSix.commCheck_ok,
    CFSG.KD.OmegaSix.enumCheck_ok, CFSG.KD.OmegaSix.relCheck_ok⟩

end Certificates
