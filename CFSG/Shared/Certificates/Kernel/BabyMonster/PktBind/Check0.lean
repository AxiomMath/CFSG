module

public import CFSG.Certificates.Kernel.BabyMonster.PktBind.Text
public import CFSG.Certificates.Kernel.BabyMonster.PktCheck
import CFSG.Certificates.Kernel.BabyMonster.PktBind.Check0
import Certificates.Kernel.BabyMonster.ForallLt

namespace CertificateChecks.KernelBM.Pkt
open CFSG.KC.BM
open CFSG.KC.BM.Pkt

public theorem lines_ok : ∀ i < 48, lineOK (lineOf CFSG.KD.PktBind.CH CFSG.KD.PktBind.S i) = true := by
  forall_lt_consts CFSG.KD.PktBind.ln 48

end CertificateChecks.KernelBM.Pkt
