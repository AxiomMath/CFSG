module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Computability.Reduce
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Ring.RingNF
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.NormNum.Ineq

/-!
# Supplementary lemmas for `Mathlib.Data.Finset.Slice`

Lemmas about notions from `Mathlib.Data.Finset.Slice` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem cof_sum_two_mul (m : ℕ) : ∑ i ∈ Finset.Icc 1 m, 2 * i = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

theorem prod_Icc_one_range {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, f i = ∏ j ∈ Finset.range k, f (j + 1) := by
  rw [Finset.range_eq_Ico, Finset.prod_Ico_add' f 0 k 1, zero_add,
    Finset.Ico_add_one_right_eq_Icc]

theorem prod_Icc_two_three (f : ℕ → ℕ) : (∏ i ∈ Finset.Icc 2 3, f i) = f 2 * f 3 := by
  have e : Finset.Icc 2 3 = {2, 3} := by decide
  rw [e]; simp

theorem prod_toNat_icc (q : ℕ) (hq : 1 ≤ q) :
    ∏ i ∈ Finset.Icc 2 3, (((q : ℤ)) ^ i - (-1) ^ i).toNat = (q ^ 2 - 1) * (q ^ 3 + 1) := by
  rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.prod_pair (by norm_num)]
  have h2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  have e2 : (((q : ℤ)) ^ 2 - (-1) ^ 2).toNat = q ^ 2 - 1 := by
    rw [show ((q : ℤ)) ^ 2 - (-1) ^ 2 = ((q ^ 2 - 1 : ℕ) : ℤ) by push_cast [h2]; ring]
    exact Int.toNat_natCast _
  have e3 : (((q : ℤ)) ^ 3 - (-1) ^ 3).toNat = q ^ 3 + 1 := by
    rw [show ((q : ℤ)) ^ 3 - (-1) ^ 3 = ((q ^ 3 + 1 : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  rw [e2, e3]

theorem prod_two_mul_le (q n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, (q ^ (2 * i) - 1) ≤ q ^ (n * (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    calc (∏ i ∈ Finset.Icc 1 n, (q ^ (2 * i) - 1)) * (q ^ (2 * (n + 1)) - 1)
        ≤ q ^ (n * (n + 1)) * q ^ (2 * (n + 1)) := Nat.mul_le_mul ih (Nat.sub_le _ _)
      _ = q ^ ((n + 1) * (n + 1 + 1)) := by rw [← pow_add]; congr 1; ring

theorem two_suN_prod_three (Q : ℤ) :
    ∏ i ∈ Finset.Icc 2 3, (Q ^ i - (-1) ^ i) = (Q ^ 2 - 1) * (Q ^ 3 + 1) := by
  have e : Finset.Icc 2 3 = {2, 3} := by decide
  rw [e]
  simp

section

theorem cast_prod_sub_one (q a b s : ℕ) (hq : 1 ≤ q) :
    ((∏ i ∈ Finset.Icc a b, (q ^ (s * i) - 1) : ℕ) : ℤ) =
      ∏ i ∈ Finset.Icc a b, ((q : ℤ) ^ (s * i) - 1) := by
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hq)]
  push_cast
  rfl

theorem crossExcCl_cast_prod {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    ((∏ i ∈ Finset.Icc 1 m, (q ^ (2 * i) - 1) : ℕ) : ℤ) =
      ∏ i ∈ Finset.Icc 1 m, ((q : ℤ) ^ (2 * i) - 1) := by
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hq)]
  push_cast
  ring

theorem k335vev_prod_1_2 (f : ℕ → ℕ) : ∏ i ∈ Finset.Icc 1 2, f i = f 1 * f 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by norm_num)]

theorem k335vev_prod_2_4 (g : ℕ → ℕ) : ∏ i ∈ Finset.Icc 2 4, g i = g 2 * g 3 * g 4 := by
  rw [show Finset.Icc 2 4 = {2, 3, 4} by decide, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

theorem k335vev_psp_prod_1_2 (q : ℕ) :
    ∏ i ∈ Finset.Icc 1 2, (q ^ (2 * i) - 1) = (q ^ 2 - 1) * (q ^ 4 - 1) := by
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by norm_num)]

theorem prod_Icc_two_five (f : ℕ → ℕ) :
    (∏ i ∈ Finset.Icc 2 5, f i) = ((f 2 * f 3) * f 4) * f 5 := by
  rw [show (5 : ℕ) = 4 + 1 by norm_num,
    Finset.prod_Icc_succ_top (show 2 ≤ (4 : ℕ) + 1 by norm_num)]
  rw [show (4 : ℕ) = 3 + 1 by norm_num,
    Finset.prod_Icc_succ_top (show 2 ≤ (3 : ℕ) + 1 by norm_num)]
  rw [show (3 : ℕ) = 2 + 1 by norm_num,
    Finset.prod_Icc_succ_top (show 2 ≤ (2 : ℕ) + 1 by norm_num)]
  rw [Finset.Icc_self, Finset.prod_singleton]

end

end CFSG
