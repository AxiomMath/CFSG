
module


public import CFSG.Sporadic.Schreier.J4SOrbits
public meta import CFSG.Sporadic.Schreier.J4SOrbits
import Certificates.Kernel.SporSch.J4S.Orbits

public section

namespace CFSG.Sporadic.J4Schreier

theorem orb1_ok : bfsOK xyGens 1 1771 orb1 = true :=
  CertificateChecks.KernelSporSch.J4Orbits.facts.1

theorem orb14_ok : bfsOK xyGens 14 276 orb14 = true :=
  CertificateChecks.KernelSporSch.J4Orbits.facts.2.1

theorem coverCheck_eq : coverCheck = true :=
  CertificateChecks.KernelSporSch.J4Orbits.facts.2.2.1

theorem orb1_closed : closedOK xyInvGens orb1.1 1771 = true :=
  CertificateChecks.KernelSporSch.J4Orbits.facts.2.2.2.1

theorem orb14_closed : closedOK xyInvGens orb14.1 276 = true :=
  CertificateChecks.KernelSporSch.J4Orbits.facts.2.2.2.2.1

theorem fixCheck_eq : fixCheck = true :=
  CertificateChecks.KernelSporSch.J4Orbits.facts.2.2.2.2.2.1

theorem orbB_ok : bfsOK gens1 2 1440 orbB = true :=
  CertificateChecks.KernelSporSch.J4Orbits.facts.2.2.2.2.2.2.1

theorem orbC_ok : bfsOK gens2 4 96 orbC = true :=
  CertificateChecks.KernelSporSch.J4Orbits.facts.2.2.2.2.2.2.2

end CFSG.Sporadic.J4Schreier
