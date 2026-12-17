module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Solomon78.HNFSound
import Certificates.Kernel.HNFFib.Facts
import Certificates.Kernel.HNFO4.Facts

public section

namespace Certificates

open CertificateChecks

open CFSG.EvenSporadicStandard.Solomon78 CFSG.Sporadic.HNSchreier in
theorem certificate26728 : 739200 ≤ (conjOrb hnfC0 (hnfRep hnfRepWords[8]!)).ncard :=
  calc 739200 = 35200 * 21 := by norm_num
    _ ≤ _ := Nat.mul_le_mul_right 21 KernelHNFO4.bound4
    _ ≤ _ := KernelHNFFib.bound8

end Certificates
