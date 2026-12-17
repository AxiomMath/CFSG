module

public import CFSG.LieType.Ree.LargeReeCentralTwoCover
public import CFSG.LocalAnalysis.ComponentInitial.SuzukiCoverBound
public import CFSG.LieType.Steinberg.CentralExt.PerfectCover

public section

universe u

namespace CFSG.RankThree.PartOne.KEXC

open Subgroup CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial CFSG.Assembly.LowTwoRank

section Main


theorem odd_center_of_suzuki_ree_model {J : Type} [Group J] [Finite J] [Group.IsPerfect J]
    {t : StatedLieTag} {m : ℕ} (hm : 5 ≤ m) (ht : t = .twistedB2 ∨ t = .twistedF4)
    (hmodel : LieModel (J ⧸ center J) t 0 2 m) : Odd (Nat.card (center J)) := by
  let η : J →* J ⧸ center J := QuotientGroup.mk' (center J)
  have hη : Function.Surjective η := QuotientGroup.mk'_surjective _
  have hker : η.ker = center J := QuotientGroup.ker_mk' _
  have hodd : Odd (Nat.card η.ker) := by
    refine LocalAnalysis.ComponentInitial.odd_card_ker_of_two_cover_trivial η hη hker.le fun θ hθ hθC h2 => ?_
    rcases ht with rfl | rfl
    · exact (even_Suzuki_catalog_perfect_central_two_kernel_bound θ hθ hθC h2 hmodel).2.1
        (by omega)
    · exact (CFSG.LieType.Ree.large_Ree_large_even_field_central_two_cover_trivial θ hθ hθC h2
        hm hmodel).1
  rwa [hker] at hodd

end Main

end CFSG.RankThree.PartOne.KEXC
