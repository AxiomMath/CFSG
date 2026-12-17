module

public import Certificates.Kernel.Sporadic.Fi24Pair.Group
import Certificates.Kernel.Sporadic.Fi24OrbL.Cls

public section

namespace Certificates

open CertificateChecks

attribute [local instance] CFSG.Sporadic.Fi24.rAction

theorem certificate17570 : 
    CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.Fi24PairOrbitFacts :=
  CFSG.KD.Fi24Pair.Group.fi24PairOrbitFacts_of (KernelFi24OrbL.bridge.letter)
    (KernelFi24OrbL.bridge.cls) (by
      rw [KernelFi24OrbL.levelLetters_eq 2 (by norm_num)]
      decide)

end Certificates
