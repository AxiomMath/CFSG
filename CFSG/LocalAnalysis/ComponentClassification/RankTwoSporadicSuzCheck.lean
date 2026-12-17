module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicSuzEnd
public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicSuzCover
public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicSuzMult6
public import Certificates.Certificate15030
public import Certificates.Certificate15033
public import Certificates.Certificate15034
public import Certificates.Certificate15036
public import Certificates.Certificate15037
public import Certificates.Certificate15038
import Certificates.Kernel.CosetJ.Rho0
import Certificates.Kernel.CosetJ.RhoJ2
import Certificates.Kernel.CosetJ.Suz2

public section

namespace CFSG.ComponentClassification.RankTwoSporadic.Suz

open CFSG.Sporadic.Recognition.SuzMultiplier

theorem sporadicCaseOdd_Suz
    (h32 : AS76b.Lemma32) (h33 : AS76b.Lemma33Three) :
    SporadicCaseOdd .Suz :=
  sporadicCaseOdd_Suz_of_check Certificates.certificate15036.choose_spec Certificates.certificate15037.choose_spec Certificates.certificate15038
    (suzCentralTwoGroupOrderBound_of_checks Certificates.certificate15030 CertificateChecks.KernelCosetJ.Rho0.check Certificates.certificate15033 Certificates.certificate15034
      CertificateChecks.KernelCosetJ.Suz2.card)
    (suzDoubleCoverTwoBLift_of_checks Certificates.certificate15030 CertificateChecks.KernelCosetJ.Rho0.check CertificateChecks.KernelCosetJ.RhoJ2.check Certificates.certificate15033
      Certificates.certificate15034 CertificateChecks.KernelCosetJ.Suz2.card) h32 h33

theorem suzMultiplierSix :
    RankTwoL3Four.SuzMultiplierSix :=
  RankTwoL3Four.suzMultiplierSix_of_checks Certificates.certificate15030 CertificateChecks.KernelCosetJ.Rho0.check Certificates.certificate15033 Certificates.certificate15034
    CertificateChecks.KernelCosetJ.Suz2.card

end CFSG.ComponentClassification.RankTwoSporadic.Suz
