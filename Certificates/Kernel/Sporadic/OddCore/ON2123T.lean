module

public import Certificates.Kernel.Sporadic.OddCore.ON2123
public import CFSG.Certificates.Kernel.Spor.DecSLProved
public import CFSG.Certificates.Kernel.Spor.PermLProved

public section

namespace CertificateChecks.KernelSpor.ON2123

open CFSG.Sporadic.ONOddCore CFSG.KS.DecSL CFSG.KS.PermL CFSG.ONSchreier.Native

theorem facts2123_proved : localFormOK localCert = true := by
  have h : localCert = decodeCert (natsSL LocAutT.chars) := by
    rw [localCert, LocAutT.eq, natsOf_ofList_proved digits]
  rw [h]
  exact CertificateChecks.KernelSpor.ON2123.localFormOK_of formK

end CertificateChecks.KernelSpor.ON2123

end
