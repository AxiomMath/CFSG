module

public import Certificates.Data.TabCo1ThreeA
import Certificates.Kernel.Co1B.C17620

namespace CertificateChecks.KernelCo1B.Bound17620

open Certificates in
open CFSG.HardMathSupport.Dickson.I271.TabCo1ThreeA in
public theorem c17620 : threeACheck () = true := by
  unfold threeACheck
  simp only [hflag, c_wfx, CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1T.wf_one, c_root, c_ne, c_pow, c_com, c_xu, c_xw, c_wf01, c_wf10, c_01,
    c_rels, c_cm, c_bound, c_prod, Bool.and_self]

end CertificateChecks.KernelCo1B.Bound17620
