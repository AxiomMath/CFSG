module

public import CFSG.RankThree.LocalRank.SolvablePrimeComplementCore
import CFSG.RankThree.PartOne.S10.AmbientTheta

namespace CFSG.RankThree.PartTwo.Sec8.Hering88C
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
variable {G : Type} [Group G] [Finite G]

public theorem normal_subgroupOf_theta (X : Subgroup G) :
    ((inSubgroup (aschbacherSolvableCore 3) X).subgroupOf (Subgroup.normalizer (X : Set G))).Normal
    := by
  refine ⟨fun n hn g => ?_⟩
  have hNP : Subgroup.normalizer (X : Set G) ≤
      Subgroup.normalizer ((inSubgroup (aschbacherSolvableCore 3) X : Subgroup G) : Set G) :=
    CFSG.RankThree.PartOne.le_normalizer_theta_of_le_normalizer Nat.prime_three le_rfl
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  have := (Subgroup.mem_normalizer_iff.mp (hNP g.2) (n : G)).mp hn
  simpa using this

end CFSG.RankThree.PartTwo.Sec8.Hering88C
