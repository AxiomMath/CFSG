module

public import CFSG.Sporadic.Recognition.McLASThreeFacts
import Certificates.Kernel.McLAS.ThreeF

namespace CertificateChecks.KernelMcLAS
open CFSG.Sporadic.Recognition.McLAS
set_option maxRecDepth 400000

public theorem threeFacts : ThreeFacts :=
  ⟨row₁_facts, row₂_facts, cover_facts, enum₁_facts⟩

end CertificateChecks.KernelMcLAS
