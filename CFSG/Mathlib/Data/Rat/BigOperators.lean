module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring.RingNF

/-!
# Supplementary lemmas for `Mathlib.Data.Rat.BigOperators`

Lemmas about notions from `Mathlib.Data.Rat.BigOperators` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem odd_geom_sum {t : ℤ} (ht : Odd t) {j : ℕ} (hj : Odd j) :
    Odd (∑ i ∈ Finset.range j, t ^ i) := by
  obtain ⟨k, rfl⟩ := hj
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, add_assoc]
    refine ih.add_even ?_
    rw [pow_succ t (2 * k + 1), ← mul_one_add]
    exact (odd_one.add_odd ht).mul_left _

end CFSG
