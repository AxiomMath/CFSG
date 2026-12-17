module

public import Certificates.Kernel.Sporadic.OddCore.ON2121
public import CFSG.Certificates.Kernel.Spor.DecSLProved

public section

namespace CertificateChecks.KernelSpor.ON2121

open CFSG.Sporadic.ONOddCore CFSG.KS.DecSL

theorem facts2121_proved :
    (List.range 12).map (fun k => (liftIdxs (liftData.cands.getD k [])).length) =
      [4, 0, 0, 4, 0, 0, 0, 0, 0, 4, 4, 0] ∧
    (List.range 12).all (fun k => (liftIdxs (liftData.cands.getD k [])).Nodup) = true := by
  simp only [CertificateChecks.KernelSpor.ON2121.liftIdxs_eq]
  decide

end CertificateChecks.KernelSpor.ON2121

end
