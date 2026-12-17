module

public import Certificates.Kernel.SmithEK.Cols
import Certificates.Kernel.SmithEK.Span

namespace CertificateChecks.KernelSmithEK

public theorem cs_len_cw : cs.L.length = 693 := by
  rw [← cs_ok, List.length_map, pts_length]

end CertificateChecks.KernelSmithEK
