module

public import CFSG.LocalAnalysis.ComponentClassification.GSYard02Simple
public import CFSG.Sporadic.Schreier.PairJ3Faithful
import Certificates.Kernel.FourJ2J3.J2Final
import Certificates.Kernel.FourJ2J3.J3Final

public section

namespace CFSG.ComponentClassification.Sol76.Sig.GSYard02

open CFSG Subgroup CFSG.Sporadic.Schreier

theorem leafJ2_holds :
    LeafSporadic .J2 := by
  intro X _ _ _ _ hX
  obtain ⟨e⟩ := hX
  exact SylowFourJoined.of_mulEquiv (e.trans CFSG.Sporadic.Schreier.j2PermEquiv).symm
    CertificateChecks.KernelFourJ2J3.sylowFourJoined_j2P_kernel

theorem leafJ3_holds :
    LeafSporadic .J3 := by
  intro X _ _ _ _ hX
  obtain ⟨e⟩ := hX
  exact SylowFourJoined.of_mulEquiv (e.trans CFSG.Sporadic.Schreier.j3PermEquiv).symm
    CertificateChecks.KernelFourJ2J3.sylowFourJoined_j3P_kernel

end CFSG.ComponentClassification.Sol76.Sig.GSYard02
