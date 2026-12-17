module

public import Certificates.Kernel.Sporadic.Fi24ThreeAK.Group
import Certificates.Kernel.Sporadic.Fi24OrbL.Cls

public section

namespace Certificates

open CertificateChecks

theorem certificate17353 : 
    CFSG.HardMathSupport.Dickson.I271.TabFi24.ThreeAFacts :=
  CFSG.KD.Fi24ThreeAK.Group.threeAFacts_of KernelFi24OrbL.bridge (by
    rw [KernelFi24OrbL.levelLetters_eq 2 (by norm_num)]
    decide)

end Certificates
