module

public import CFSG.GF2Type.Smith1979W3.Cert690.Census.Base
public import Certificates.Certificate690004
public import Certificates.Kernel.Cert690.CensSMGoal
public import Certificates.Kernel.Cert690.CensSPGoal

public section

namespace CFSG.GF2Type.Smith1979W3.Cert690

theorem censusPlusProp_holds :
    CensusPlusProp :=
  censusPlus_sound_of Certificates.certificate690004.1 CertificateChecks.KernelC690.CensSP.censusLGoalP

theorem censusMinusProp_holds :
    CensusMinusProp :=
  censusMinus_sound_of Certificates.certificate690004.2 CertificateChecks.KernelC690.CensSM.censusLGoalM

end CFSG.GF2Type.Smith1979W3.Cert690

end
