module

public import CFSG.LocalAnalysis.EvenSporadicStandard.M22Std.FusionCheck

public section

open CFSG.EvenSporadicStandard.M22Std.FusionCheck

namespace CertificateChecks.Batch24783

open CFSG.EvenSporadicStandard.M22Std.FusionCheck

public theorem fixedCheck_0 : fixedCheck = true := by
  decide +kernel

end CertificateChecks.Batch24783

namespace Certificates

open CertificateChecks

end Certificates
