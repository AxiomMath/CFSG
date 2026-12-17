module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Tactic.NormNum.Ineq
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Tactic.NormNum.Prime

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.Prime.Infinite`

Lemmas about notions from `Mathlib.Data.Nat.Prime.Infinite` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem not_sq_dvd_factorial {p : ℕ} (hp : p.Prime) : ¬ p ^ 2 ∣ p.factorial := by
  intro h
  have h1 : p * p ∣ p * (p - 1).factorial := by
    rw [Nat.mul_factorial_pred hp.ne_zero, ← sq]
    exact h
  have h2 : p ∣ (p - 1).factorial := Nat.dvd_of_mul_dvd_mul_left hp.pos h1
  rw [hp.dvd_factorial] at h2
  have := hp.two_le
  omega

theorem prime_dvd_half_factorial {r m : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrm : r ≤ m) :
    r ∣ m.factorial / 2 := by
  have h1 : r ∣ m.factorial := Nat.dvd_factorial hr.pos hrm
  have h2 : 2 ∣ m.factorial := Nat.dvd_factorial (by norm_num) (le_trans hr.two_le hrm)
  have h3 : m.factorial = 2 * (m.factorial / 2) := (Nat.mul_div_cancel' h2).symm
  rw [h3] at h1
  exact (Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hr Nat.prime_two).2 hr2) h1)

section

theorem cubic_strictMonoOn :
    StrictMonoOn (fun q : ℕ => q * (q ^ 2 - 1)) (Set.Ici 1) := by
  intro a ha b _ hab
  have ha2 : 1 ≤ a ^ 2 := by nlinarith only [show 1 ≤ a from ha]
  exact Nat.mul_lt_mul_of_lt_of_lt hab
    (Nat.sub_lt_sub_right ha2 (Nat.pow_left_strictMono (by decide : 2 ≠ 0) hab))

lemma not_cube_dvd_factorial_eleven {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ p ^ 3 ∣ Nat.factorial 11 := by
  intro h
  have hp11 : p ≤ 11 :=
    (hp.dvd_factorial).1 ((dvd_pow_self p (by norm_num)).trans h)
  have key : ∀ p < 12, p.Prime → 5 ≤ p → ¬ p ^ 3 ∣ Nat.factorial 11 := by decide
  exact key p (by omega) hp hp5 h

theorem not_sq_dvd_factorial_nine {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ¬ p ^ 2 ∣ Nat.factorial 9 := by
  intro h
  have hd : p ∣ Nat.factorial 9 := (dvd_pow_self p (by norm_num)).trans h
  have hle : p ≤ 9 := (hp.dvd_factorial).mp hd
  interval_cases p <;> (first | (norm_num at hp; done) | norm_num at h)

end

end CFSG
