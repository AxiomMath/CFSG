module

public import CFSG.HardMathSupport.Solomon.Coordinator.McLTypeFactsSmall
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator

theorem mcltf_isSimpleGroup_SL {n : ℕ} (hn : 3 ≤ n) :
    IsSimpleGroup (Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) := by
  obtain ⟨-, hsimple, -⟩ := CFSG.LinearGroups.linear_projective_simple (K := ZMod 2) (n := n)
    (by omega) (Or.inl hn)
  exact ((QuotientGroup.quotientMulEquivOfEq (center_SL_eq_bot (by omega))).trans
    QuotientGroup.quotientBot).symm.isSimpleGroup

theorem mcltf_facts_SL {n : ℕ} (hn : 3 ≤ n) :
    mcltf_Facts (Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) := by
  have := mcltf_isSimpleGroup_SL hn
  exact mcltf_facts_of_simple (exists_mul_ne_of_perfect
    (ClassicalModels.specialLinear_isPerfect_of_three_le hn).commutator_eq_top)

@[expose] noncomputable def mcltf_SLEquiv (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) (ZMod 2) ≃* ↥(CFSG.Open.StatedSL n (ZMod 2)) :=
  (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL n (ZMod 2)).trans
    (MulEquiv.subgroupCongr rfl)

theorem mcltf_facts_statedSL {n : ℕ} (hn : 2 ≤ n) :
    mcltf_Facts ↥(CFSG.Open.StatedSL n (ZMod 2)) := by
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    exact mcltf_facts_of_mulEquiv (mcltf_SLEquiv 2).symm mcltf_facts_SL22
  · exact mcltf_facts_of_mulEquiv (mcltf_SLEquiv n).symm (mcltf_facts_SL h)

end CFSG.HardMathSupport.Solomon.Coordinator
