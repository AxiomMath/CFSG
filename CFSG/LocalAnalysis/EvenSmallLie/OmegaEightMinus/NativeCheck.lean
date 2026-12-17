
module

import Certificates.Kernel.OmegaEight.Bridge3002
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEightMinus.NativeSylowDefs

public section

namespace CFSG.EvenSmallLie.OmegaEightMinus

theorem ns_check : nsCheck = true :=
  CertificateChecks.KernelO8.cert3002.1

theorem sa_facts : SAFacts :=
  CertificateChecks.KernelO8.cert3002.2.2.2.2.2.2.2.2.2.1

end CFSG.EvenSmallLie.OmegaEightMinus
