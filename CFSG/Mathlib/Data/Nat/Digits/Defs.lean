module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.BasicAux
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.SuccPred.Nat

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.Digits.Defs`

Lemmas about notions from `Mathlib.Data.Nat.Digits.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma ggQ2xE7c_ofDigits_digid (b : ℕ) (hb : 1 < b) :
    ∀ (L : List ℕ), (∀ x ∈ L, x < b) → ∀ i, i < L.length →
      Nat.ofDigits b L / b ^ i % b = L.getD i 0 := by
  intro L
  induction L with
  | nil => intro _ i hi; exact absurd hi (by simp)
  | cons a t ih =>
      intro hL i hi
      cases i with
      | zero =>
          rw [Nat.ofDigits_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hL a (by simp))]
      | succ j =>
          rw [Nat.ofDigits_cons, List.getD_cons_succ]
          have hdiv : (a + b * Nat.ofDigits b t) / b = Nat.ofDigits b t := by
            rw [Nat.add_mul_div_left a _ (by omega)]
            rw [Nat.div_eq_of_lt (hL a (by simp))]
            exact Nat.zero_add _
          rw [Nat.pow_succ, Nat.mul_comm (b ^ j) b, ← Nat.div_div_eq_div_mul, hdiv]
          exact ih (by intro x hx; exact hL x (by simp [hx])) j (by simpa using hi)

end CFSG
