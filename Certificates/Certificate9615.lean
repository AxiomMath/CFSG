module

public import CFSG.RankThree.PartTwo.Sec4.T444.Item434F42Data

public section

open CFSG.RankThree.PartTwo.Sec4.Item434F42

namespace CertificateChecks.Batch9615

open CFSG.RankThree.PartTwo.Sec4.Item434F42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
public theorem f42_check : f42Check f42Data = true := by
  decide +kernel

end CertificateChecks.Batch9615

namespace Certificates

open CertificateChecks

end Certificates
