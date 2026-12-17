module

public import CFSG.LieType.Chevalley.RootOps.Cert.G2Tab
public import CFSG.LieType.Chevalley.RootOps.Cert.G2Simple
public import Certificates.Certificate73
public import Certificates.Certificate74
public import Certificates.Certificate75
public import Certificates.Certificate113
public import Certificates.Certificate114

public section

namespace CFSG.LieType.Chevalley.RootOps

open CFSG.Blueprint.Chevalley

theorem dataChecks_G2 : DataChecks .G2 := by
  refine dataChecks_of CertificateChecks.Batch75.g2_tabCheck CertificateChecks.Batch75.g2_allValid ?_ fun j => ?_
  · rw [Tag.rootCertificate_length]
    exact CertificateChecks.Batch73.g2_conjRange_0_12
  · fin_cases j
    · exact g2_simpleRow_0
    · exact g2_simpleRow_1

end CFSG.LieType.Chevalley.RootOps
