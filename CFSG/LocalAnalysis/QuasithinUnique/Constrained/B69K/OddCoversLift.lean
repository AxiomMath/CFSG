module

public import CFSG.RankThree.PerfectCover.HopfCover
import CFSG.RankThree.PerfectCover.HopfCentralCoversSetup

public noncomputable section

namespace CFSG.Quasithin.B69K.OddCovers

open Subgroup CFSG.RankThree.PerfectCover

theorem card_center_dvd_hopfMultiplier {L X : Type} [Group L] [Finite L] [Group X]
    (hL : Group.IsPerfect L) (e : L ⧸ center L ≃* X) :
    Nat.card (center L) ∣ Nat.card (hopfMultiplier X) := by
  let q := centralQuotientMap e
  have hq : Function.Surjective q := centralQuotientMap_surjective e
  have hk : q.ker = center L := centralQuotientMap_ker e
  have : Finite X := finite_of_surjective_monoidHom q hq
  have : Group.IsPerfect X := Group.IsPerfect.ofSurjective (f := q) hq
  let ψ : hopfMultiplier X →* q.ker := hopfMultiplierToKer q hq hk.le
  have hψ : Function.Surjective ψ := hopfMultiplierToKer_surjective q hq hk.le
  have h1 : Nat.card q.ker ∣ Nat.card (hopfMultiplier X) := Subgroup.card_dvd_of_surjective hψ
  rwa [hk] at h1

theorem mulEquiv_of_lift {S₀ E : Type} [Group S₀] [Group E] [Finite S₀] [Finite E] (α : S₀ →* E)
    (hα : Function.Surjective α) (hcard : Nat.card S₀ = Nat.card E) : Nonempty (S₀ ≃* E) :=
  ⟨MulEquiv.ofBijective α ((Nat.bijective_iff_surjective_and_card α).mpr ⟨hα, hcard⟩)⟩

end CFSG.Quasithin.B69K.OddCovers
