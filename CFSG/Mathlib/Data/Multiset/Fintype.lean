module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Tactic.IntervalCases
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.List.FinRange
public import Init.Data.List.Nat.Pairwise
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.NormNum.BigOperators

/-!
# Supplementary lemmas for `Mathlib.Data.Multiset.Fintype`

Lemmas about notions from `Mathlib.Data.Multiset.Fintype` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem countP_range_sum (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = ∑ i : Fin n, if p i = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Fin.sum_univ_castSucc]
    simp

theorem prod_dvd_of_le_four {n : ℕ} (hn : n ≤ 4) :
    ∏ i : Fin n, (2 ^ n - 2 ^ (i : ℕ)) ∣ 20160 := by
  interval_cases n <;> decide +kernel

theorem sum_fin_val (d : ℕ) : ∑ i : Fin d, (i : ℕ) = d * (d - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i) d, ← Finset.sum_range_id_mul_two d,
    Nat.mul_div_cancel _ two_pos]

theorem telescope_le {r : ℕ} (f : Fin (r + 1) → ℕ) (a : Fin r → ℕ)
    (h : ∀ i : Fin r, f i.castSucc + a i ≤ f i.succ) : f 0 + ∑ i, a i ≤ f (Fin.last r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h' := ih (fun i => f i.succ) (fun i => a i.succ) fun i => h i.succ
    rw [Fin.sum_univ_succ]
    have h0 := h 0
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0
    have hl : f (Fin.last (r + 1)) = f (Fin.last r).succ := rfl
    rw [hl]
    have h1 : f (0 : Fin (r + 1)).succ = f 1 := rfl
    simp only [h1] at h'
    omega

section

theorem not_dvd_card_GL_two {n : ℕ} (hn : n ≤ 6) :
    ¬ 3 ^ 5 ∣ ∏ i : Fin n, (2 ^ n - 2 ^ (i : ℕ)) := by
  interval_cases n <;> simp [Fin.prod_univ_succ]

theorem not_eleven_dvd_prod {n : ℕ} (hn : n ≤ 9) :
    ¬ 11 ∣ ∏ i : Fin n, (2 ^ n - 2 ^ (i : ℕ)) := by
  interval_cases n <;> norm_num [Fin.prod_univ_succ]

theorem not_seven_dvd_prod_of_le_five {d : ℕ} (hd : d ≤ 5) :
    ¬ 7 ∣ ∏ i : Fin d, (3 ^ d - 3 ^ (i : ℕ)) := by
  interval_cases d <;> decide

lemma prod_gl_four : (∏ i : Fin 4, ((2 : ℕ) ^ 4 - 2 ^ (i : ℕ))) = 20160 := by
  decide +kernel

section

open Matrix
variable (F : Type) [Field F] [CharP F 2] (k : Type) [Field k] [Algebra F k] [CharP k 2] {f : ℕ}

omit [CharP F 2] [Algebra F k] [CharP k 2] in
theorem sum_two_pow_fin (f : ℕ) : ∑ i : Fin f, 2 ^ (i : ℕ) = 2 ^ f - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) f, Nat.geomSum_eq (le_refl 2)]
  simp

end

end

end CFSG
