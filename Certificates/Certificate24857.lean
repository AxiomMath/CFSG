module

public import CFSG.LocalAnalysis.EvenSporadicStandard.M24Std.SplitBLiftData
public import Certificates.Certificate11003

public section

namespace CertificateChecks.Batch24857

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
public theorem liftBData_0 : CFSG.EvenSporadicStandard.M24Std.SplitB.LiftBData := by
  decide +kernel

end CertificateChecks.Batch24857

namespace Certificates

open CertificateChecks

end Certificates
