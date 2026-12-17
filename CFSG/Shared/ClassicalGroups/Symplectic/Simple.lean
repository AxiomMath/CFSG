module

public import CFSG.Assembly.GL83LieDefs
import CFSG.ClassicalGroups.Symplectic.ProjectivePerfect
import CFSG.ClassicalGroups.Symplectic.Simple
import CFSG.LinearAlgebra.LinearGroups.Generation

namespace CFSG.RankThree.PartTwo.Sec21.Item211Lie3Proof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.Assembly (IsElemAbelian)
open CFSG.Assembly.LowTwoRank
open Matrix
variable {K : Type} [Field K]

public theorem center_statedProj_statedSp_eq_bot [Finite K] (hK4 : 4 ≤ Nat.card K) :
    Subgroup.center (StatedProj (StatedSp 2 K)) = ⊥ := by
  have : IsSimpleGroup (StatedProj (StatedSp 2 K)) :=
    CFSG.ClassicalGroups.Symplectic.isSimpleGroup_statedProj_statedSp K 2 (by norm_num)
      (Or.inl (Or.inr hK4))
  have : Group.IsPerfect (StatedProj (StatedSp 2 K)) :=
    CFSG.ClassicalGroups.Symplectic.isPerfect_statedSp_quotient 2 K
      (Or.inl (CFSG.LinearGroups.exists_finset_card_eq_four hK4)) _
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (StatedProj (StatedSp 2 K)))
    with h1 | h1
  · exact h1
  · exfalso
    have h2 := (commutator_eq_bot_iff_center_eq_top (StatedProj (StatedSp 2 K))).2 h1
    rw [Group.IsPerfect.commutator_eq_top] at h2
    exact top_ne_bot h2

end CFSG.RankThree.PartTwo.Sec21.Item211Lie3Proof
