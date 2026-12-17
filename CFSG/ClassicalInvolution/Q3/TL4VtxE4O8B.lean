module

import Certificates.Kernel.OmegaEight.Quat125Cert
public import CFSG.ClassicalInvolution.Q3.TL4VtxE4O8Defs
public import CFSG.ClassicalInvolution.Q3.TL4VtxE4Q8B

public section

namespace CFSG.ClassicalInvolution.Q3.TL4.E4O8

open CFSG.EvenSmallLie.OmegaEight CFSG.Monster.B.Co2
open CFSG.ClassicalInvolution.Generic


theorem gen_comm_x0 : gen 8 * mainPerm 0 = mainPerm 0 * gen 8 ∧
    gen 9 * mainPerm 0 = mainPerm 0 * gen 9 :=
  ⟨CertificateChecks.KernelO8.Q125.q125_cert.2.2.1.1, CertificateChecks.KernelO8.Q125.q125_cert.2.2.1.2.1⟩

theorem ws_comm_x0 : ∀ k ∈ [1, 3, 4], wsP.getD k 1 * mainPerm 0 = mainPerm 0 * wsP.getD k 1 :=
  CertificateChecks.KernelO8.Q125.q125_cert.2.2.1.2.2.1

end CFSG.ClassicalInvolution.Q3.TL4.E4O8
