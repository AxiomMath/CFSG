module

public import CFSG.LocalAnalysis.OddStandard.AltStdSmall4G2Lift8Data

public section

namespace CertificateChecks.Batch36406

open CFSG.OddStandard.AltStdSmall4.G2

set_option maxHeartbeats 0 in
public theorem lift8Check_36406 : lift8Check () = true := by
  decide +kernel

end CertificateChecks.Batch36406

namespace Certificates

open CertificateChecks

end Certificates
