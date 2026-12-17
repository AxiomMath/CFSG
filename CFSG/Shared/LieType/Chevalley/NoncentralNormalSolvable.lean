module

public import CFSG.Blueprint.Chevalley
import CFSG.LieType.Chevalley.AdjointCenter
import CFSG.LieType.Chevalley.NoncentralNormalSolvable
import CFSG.LieType.Chevalley.OppositeNoncommutativity

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp.ExcCopy
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem isSimpleGroup_adjointGroup_of_perfect (τ : Tag) (k : Type) [Field k] [Finite k]
    (hperf : Group.IsPerfect (adjointGroup τ k)) :
    IsSimpleGroup (adjointGroup τ k) ∧ ∃ x y : adjointGroup τ k, x * y ≠ y * x := by
  have hnc := (opposite_simple_root_noncommutativity τ k).2.2.1
  have : Nontrivial (adjointGroup τ k) := by
    obtain ⟨a, b, hab⟩ := hnc
    exact ⟨⟨a * b, b * a, hab⟩⟩
  have hZ : Subgroup.center (adjointGroup τ k) = ⊥ := center_adjointGroup_eq_bot
  refine ⟨IsSimpleGroup.mk fun M hM => ?_, hnc⟩
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  · right
    have hnot : ¬ M ≤ Subgroup.center (adjointGroup τ k) := by
      rw [hZ]
      exact fun h => hbot (le_bot_iff.1 h)
    have hsolv := (noncentral_normal_solvable_quotient τ k M hnot).2.1
    by_contra htop
    have : Nontrivial (adjointGroup τ k ⧸ M) := by
      rw [← not_subsingleton_iff_nontrivial, QuotientGroup.subsingleton_iff]
      exact htop
    exact Group.IsPerfect.not_isSolvable _ hsolv

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp.ExcCopy
