module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.Colex

namespace CFSG

public theorem testBit_sum_pow (S : Finset ℕ) (j : ℕ) :
    (∑ u ∈ S, 2 ^ u).testBit j = decide (j ∈ S) := by
  have key : j ∈ (∑ u ∈ S, 2 ^ u).bitIndices ↔ j ∈ S := by
    rw [← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  rw [Nat.mem_bitIndices] at key
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact key

end CFSG
