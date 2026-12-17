module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.L246B42RuCheckInputs
public import Certificates.Kernel.SporSch.Ru.Gens

namespace CertificateChecks.Batch260392
open CFSG.KS.Raw
open CFSG.QuasithinUnique.Bridge.RuExcl
open CertificateChecks.KernelSporSch.RuG

public theorem a0P : ruA0P = (unpack 4060 12 A0, unpack 4060 12 A0I) := by
  unfold ruA0P
  rw [(inv_of a0_eq pA0).1, a0_eq]

end CertificateChecks.Batch260392
