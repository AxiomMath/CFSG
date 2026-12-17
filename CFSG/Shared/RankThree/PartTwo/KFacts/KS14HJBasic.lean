module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.RankThree.LocalRank.SolvablePrimeComplementCore
import CFSG.RankThree.PartTwo.KFacts.KS14HJBasic

namespace CFSG.RankThree.PartTwo.Sec16
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem three_dvd_card_of_j2 {L : Subgroup G}
    (hJ : Nonempty (↥L ⧸ aschbacherSolvableCore 3 ↥L ≃* CFSG.Blueprint.NativeSporadic.J2)) :
    3 ∣ Nat.card L := by
  have hc : Nat.card (↥L ⧸ aschbacherSolvableCore 3 ↥L) = 604800 := KFacts.KS14.card_eq_of_j2 hJ
  refine (show (3 : ℕ) ∣ 604800 by norm_num).trans ?_
  rw [← hc]
  exact Subgroup.card_quotient_dvd_card _

end CFSG.RankThree.PartTwo.Sec16
