module

public import CFSG.RankThree.LocalRank.SolvablePrimeComplementCore
import CFSG.RankThree.PartTwo.Sec19.Step1914E

namespace CFSG.RankThree.PartTwo.Sec19.SimsC198
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo

public theorem theta_eq_pCore_two_of_simple {I : Type} [Group I] [Finite I]
    [IsSimpleGroup (I ⧸ CFSG.pCore 2 I)] [Group.IsPerfect (I ⧸ CFSG.pCore 2 I)] :
    aschbacherSolvableCore 3 I = CFSG.pCore 2 I := by
  refine theta_eq_pCore_two_of_solvable fun N hN hs => ?_
  have := hN
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with h | h
  · exact h
  · exfalso
    subst h
    have hsolv : Group.IsSolvable (I ⧸ CFSG.pCore 2 I) :=
      Group.isSolvable_of_surjective
        (f := ((Subgroup.topEquiv : (⊤ : Subgroup (I ⧸ CFSG.pCore 2 I)) ≃*
          (I ⧸ CFSG.pCore 2 I)) : (⊤ : Subgroup (I ⧸ CFSG.pCore 2 I)) →* (I ⧸ CFSG.pCore 2 I)))
        Subgroup.topEquiv.surjective
    exact Group.IsPerfect.not_isSolvable (I ⧸ CFSG.pCore 2 I) hsolv

end CFSG.RankThree.PartTwo.Sec19.SimsC198
