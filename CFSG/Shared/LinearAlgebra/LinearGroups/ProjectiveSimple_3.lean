module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
import CFSG.Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma513Ns
open scoped LinearAlgebra.Projectivization

public theorem center_psl_eq_bot {K : Type} [Field K] [Finite K] {n : ℕ}
    (hn : 2 ≤ n) : Subgroup.center (Matrix.ProjectiveSpecialLinearGroup (Fin n) K) = ⊥ := by
  obtain ⟨-, -, -, -, hfaith, h2, -⟩ := CFSG.LinearGroups.linear_projective_action (K := K) hn
  have hcard : 3 ≤ Nat.card (ℙ K (Fin n → K)) := by
    rw [Projectivization.card_of_finrank K (Fin n → K) (by simp : Module.finrank K (Fin n → K) = n)]
    have hK : 2 ≤ Nat.card K := Finite.one_lt_card
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range n := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun i => Nat.card K ^ i) hsub
    rw [Finset.sum_pair (by norm_num)] at hle
    simp only [pow_zero, pow_one] at hle
    omega
  exact center_eq_bot_of_two_pretransitive h2 hcard

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma513Ns
