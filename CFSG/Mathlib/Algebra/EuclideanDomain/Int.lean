module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Computability.Reduce
public import Mathlib.Tactic.Ring.RingNF
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.Algebra.EuclideanDomain.Int`

Lemmas about notions from `Mathlib.Algebra.EuclideanDomain.Int` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem toNat_even {q i : ℕ} (hq : 1 ≤ q) (hi : Even i) :
    ((q : ℤ) ^ i - (-1 : ℤ) ^ i).toNat = q ^ i - 1 := by
  rw [hi.neg_one_pow]
  have : 1 ≤ q ^ i := Nat.one_le_pow _ _ hq
  have h : ((q : ℤ) ^ i - 1) = ((q ^ i - 1 : ℕ) : ℤ) := by push_cast [this]; ring
  rw [h, Int.toNat_natCast]

theorem twisted_factor_of_even {q : ℕ} (hq : 1 ≤ q) {i : ℕ} (hi : Even i) :
    ((q : ℤ) ^ i - (-1 : ℤ) ^ i).toNat = q ^ i - 1 := by
  have hqi : 1 ≤ q ^ i := Nat.one_le_pow _ _ hq
  have hc : ((q : ℤ) ^ i) = ((q ^ i : ℕ) : ℤ) := by push_cast; rfl
  rw [hc, hi.neg_one_pow]
  omega

section

variable {n : ℕ}

theorem single_comp_swap (a p q : Fin n) (x : ℤ) :
    Pi.single a x ∘ Equiv.swap p q = Pi.single (Equiv.swap p q a) x := by
  rw [Pi.single_comp_equiv, Equiv.symm_swap]

end

section

theorem toNat_pow_sub_neg_one_pow (q i : ℕ) (hq : 1 ≤ q) (hi : Even i) :
    (((q : ℕ) : ℤ) ^ i - (-1) ^ i).toNat = q ^ i - 1 := by
  have h1 : 1 ≤ q ^ i := Nat.one_le_pow _ _ hq
  rw [hi.neg_one_pow]
  have : ((q : ℤ) ^ i - 1) = ((q ^ i - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [this, Int.toNat_natCast]

end

end CFSG
