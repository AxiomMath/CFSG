module

public import CFSG.LocalAnalysis.EvenSporadicStandard.M24Std.Sym6Check
public import Certificates.Certificate11003

public section

namespace CertificateChecks.Batch24865

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
public theorem sigEnum_0 : CFSG.EvenSporadicStandard.M24Std.Sym6.SigEnum := by
  decide +kernel

end CertificateChecks.Batch24865

namespace Certificates

open CertificateChecks

end Certificates
