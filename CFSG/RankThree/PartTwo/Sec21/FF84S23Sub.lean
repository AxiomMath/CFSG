module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PPrimeCore
public import Mathlib.GroupTheory.IsSubnormal
import CFSG.Shared.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PPrimeCore

public section

namespace CFSG.RankThree.PartTwo.Sec21.FF84

open Subgroup

section Subnormal

variable {G : Type} [Group G] [Finite G] {p : ℕ}

theorem le_pPrimeCore_of_isSubnormal' [Fact p.Prime] {A : Subgroup G} (hA : A.IsSubnormal)
    (hcop : Nat.Coprime p (Nat.card A)) : A ≤ CFSG.pPrimeCore p G := by
  refine le_trans ?_ (LocalAnalysis.RankThreeTheoremC.comp618_map_pPrimeCore_le hA)
  have htop : (⊤ : Subgroup A) ≤ CFSG.pPrimeCore p A := by
    refine le_sSup ⟨inferInstance, ?_⟩
    simpa using hcop
  intro a ha
  exact ⟨⟨a, ha⟩, htop (Subgroup.mem_top _), rfl⟩

theorem dvd_card_of_isSubnormal' (hp : p.Prime) (hcore : CFSG.pPrimeCore p G = ⊥)
    {H : Subgroup G} (hH : H.IsSubnormal) (hne : H ≠ ⊥) : p ∣ Nat.card H := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hdvd
  have hle := le_pPrimeCore_of_isSubnormal' hH ((Nat.Prime.coprime_iff_not_dvd hp).mpr hdvd)
  rw [hcore, le_bot_iff] at hle
  exact hne hle

end Subnormal

end CFSG.RankThree.PartTwo.Sec21.FF84
