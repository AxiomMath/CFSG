module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.Sp62LocalData
import Certificates.Kernel.Sp62L.Glue

public section

namespace Certificates

open CertificateChecks

open CFSG.AGLEmbedding.KFactProofs.Sp62Local in
theorem certificate9440 : chkT = true ∧ chkB = true ∧ chkE = true ∧ chkD = true :=
  ⟨KernelSp62L.chkT_ok, KernelSp62L.chkB_ok, KernelSp62L.chkE_ok, KernelSp62L.chkD_ok⟩

end Certificates

end

namespace CertificateChecks.KernelSp62L
open CFSG.AGLEmbedding.KFactProofs.Sp62Local
open CFSG.Quasithin.G2U
open CFSG.KC.Sp62L

public theorem check5169 : allCheck (fun x => !(commB x cSg) || inZ x) (tabOf gensB 27) = true := by
  rw [(of_replayB ch9440rb_).1]
  exact ch5169_

end CertificateChecks.KernelSp62L
