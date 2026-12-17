module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Solomon78.HNFSound
import Certificates.Kernel.HNFFib.Facts
import Certificates.Kernel.HNFOrb.Facts

public section

namespace Certificates

open CertificateChecks

open CFSG.EvenSporadicStandard.Solomon78 CFSG.Sporadic.HNSchreier in
theorem certificate26726 : 277200 ≤ (conjOrb hnfC0 (hnfRep hnfRepWords[6]!)).ncard :=
  calc 277200 = 5775 * 48 := by norm_num
    _ ≤ _ := Nat.mul_le_mul_right 48 KernelHNFOrb.bound3
    _ ≤ _ := KernelHNFFib.bound6

end Certificates
