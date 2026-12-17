module

public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation
import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
import CFSG.LocalAnalysis.ComponentInitial.LinearCoverModel

namespace CFSG.SeitzReduction.LinearPilot
open Matrix
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial
variable {n : ℕ} {K : Type*} [Field K]

public theorem center_projectiveSL_eq_bot' (hn : 3 ≤ n) :
    Subgroup.center (LinearFlag.projectiveSL n K) = ⊥ := by
  have hsimple : IsSimpleGroup (LinearFlag.projectiveSL n K) := by
    have := (CFSG.LinearGroups.linear_projective_simple (K := K) (n := n) (by omega)
      (Or.inl hn)).2.1
    exact (LinearCover.projectiveSpecialLinearEquivProjectiveSL n K).symm.isSimpleGroup
  have hperf : Group.IsPerfect (LinearFlag.projectiveSL n K) := by
    have := CFSG.LinearGroups.linear_projective_perfect (K := K) (n := n) (by omega) (Or.inl hn)
    exact Group.IsPerfect.ofSurjective
      (f := (LinearCover.projectiveSpecialLinearEquivProjectiveSL n K).toMonoidHom)
      (LinearCover.projectiveSpecialLinearEquivProjectiveSL n K).surjective
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
      (Subgroup.center (LinearFlag.projectiveSL n K)) with h | h
  · exact h
  · exfalso
    have h1 := (commutator_eq_bot_iff_center_eq_top (LinearFlag.projectiveSL n K)).2 h
    rw [Group.IsPerfect.commutator_eq_top] at h1
    exact top_ne_bot h1

end CFSG.SeitzReduction.LinearPilot

namespace CFSG.RankThree.PartTwo.Sec4
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix

public theorem isSimpleGroup_projectiveSL_three (K : Type) [Field K] :
    IsSimpleGroup (projectiveSL 3 K) :=
  have := (CFSG.LinearGroups.linear_projective_simple (K := K) (n := 3) (by norm_num)
    (Or.inl le_rfl)).2.1
  (LinearCover.projectiveSpecialLinearEquivProjectiveSL 3 K).symm.isSimpleGroup

end CFSG.RankThree.PartTwo.Sec4
