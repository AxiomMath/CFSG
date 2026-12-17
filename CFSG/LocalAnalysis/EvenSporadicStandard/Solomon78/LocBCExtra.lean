module

public import CFSG.Sporadic.Co1Block.TwoBComp
public import Certificates.Certificate26683
import Certificates.Kernel.Sporadic.Co1Row26683.GlueD
public import CFSG.LocalAnalysis.EvenSporadicStandard.Solomon78.LocBCData
public meta import CFSG.LocalAnalysis.EvenSporadicStandard.Solomon78.LocBCData
public meta import CFSG.Sporadic.Co1Block.XFix

public noncomputable section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.EvenSporadicStandard.Solomon78

open CFSG.Sporadic.Co1Schreier CFSG.Sporadic.Co1Block

section Extra


theorem co1_card_ker_le : Nat.card (triHom : C₁ →* Equiv.Perm (Fin 1365)).ker ≤ 4 := by
  obtain ⟨t, ht, h8⟩ := exists_card_range_ker
  obtain ⟨c, hc⟩ := CertificateChecks.KernelSpor.Co1Row26683.co1_exists_not_mem_K
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht0 : t ≠ 0 := by
      rintro rfl
      have : 0 < Nat.card (triHom : C₁ →* Equiv.Perm (Fin 1365)).range := Nat.card_pos
      omega
    have ht1 : t = 1 := by omega
    subst ht1
    have hD : twoBD = (triHom : C₁ →* Equiv.Perm (Fin 1365)).range :=
      Subgroup.eq_of_le_of_card_ge twoBD_le_range (by rw [ht, mul_one])
    exact hc (hD ▸ ⟨c, rfl⟩)
  have : 2 * Nat.card (triHom : C₁ →* Equiv.Perm (Fin 1365)).ker ≤
      t * Nat.card (triHom : C₁ →* Equiv.Perm (Fin 1365)).ker := Nat.mul_le_mul_right _ ht2
  omega

end Extra

end CFSG.EvenSporadicStandard.Solomon78
