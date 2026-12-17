module

public import CFSG.LargeExtraspecial.S63DSchurInputs

public section

open CFSG.LargeExtraspecial.S63

namespace CertificateChecks.Batch21180

open CFSG.LargeExtraspecial.S63

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
public theorem d4SplitCheck_eq : d4SplitCheck = true := by
  decide +kernel

end CertificateChecks.Batch21180

namespace Certificates

open CertificateChecks

end Certificates
