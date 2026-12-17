module

public import CFSG.LocalAnalysis.EvenSporadicStandard.M24Std.SplitBLetters
public import Certificates.Certificate11003

public section

namespace CertificateChecks.Batch24858

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
public theorem letterData_0 : CFSG.EvenSporadicStandard.M24Std.SplitB.LetterData := by
  decide +kernel

end CertificateChecks.Batch24858

namespace Certificates

open CertificateChecks

end Certificates
