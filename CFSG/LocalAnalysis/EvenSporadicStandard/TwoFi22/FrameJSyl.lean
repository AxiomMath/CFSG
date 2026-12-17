module

public import CFSG.Sporadic.Fi22.Classes
import Certificates.Kernel.Fi22Flag.Sound

public section

namespace CFSG.EvenSporadicStandard.TwoFi22.FrameJ

open CFSG.Sporadic.Th CFSG.Sporadic.Fi22

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem isPGroup_slvl_zero :
    IsPGroup 2 (slvl 0) := IsPGroup.of_card (n := 17) (by rw [card_slvl_zero]; norm_num)

theorem card_D_slvl_le :
    Nat.card {x : J // x ∈ D ∧ x ∈ slvl 0} ≤ 22 := by
  have hidx : ¬ 2 ∣ (slvl 0).index := by rw [slvl_index]; decide
  have h := CertificateChecks.KernelFi22Flag.card_D_sylow_le (isPGroup_slvl_zero.toSylow hidx)
  rwa [IsPGroup.toSylow_coe] at h

end CFSG.EvenSporadicStandard.TwoFi22.FrameJ
