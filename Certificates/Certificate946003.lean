module

public import CFSG.LocalAnalysis.StandardType.GGStepTwoToralCertData
import all CFSG.LocalAnalysis.StandardType.GGStepTwoToralCertData

public section

open CFSG.StandardType.StepTwoToralCert

namespace CertificateChecks.Batch946003

open CFSG.StandardType.StepTwoToralCert

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
public theorem check_0 : splitT0OK = true := by
  decide +kernel

end CertificateChecks.Batch946003

namespace Certificates

open CertificateChecks

end Certificates
