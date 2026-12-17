module

public import CFSG.LocalAnalysis.EvenSporadicStandard.M24Std.QuadDataDefs
public import Certificates.Certificate11003

public section

namespace CertificateChecks.Batch24847

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
public theorem qdGen45Data_0 : CFSG.EvenSporadicStandard.M24Std.QdGen45Data := by
  decide +kernel

end CertificateChecks.Batch24847

namespace Certificates

open CertificateChecks

end Certificates
