module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Ineq

/-!
# `CFSG.burnsideA35_not_sq_dvd`

A lemma about notions from `Mathlib.Data.Nat.Prime.Defs`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

theorem burnsideA35_not_sq_dvd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    ¬ q ^ 2 ∣ 443520 := by
  intro h
  have hle : q ^ 2 ≤ 443520 := Nat.le_of_dvd (by norm_num) h
  have hlt : q < 666 := by nlinarith
  have key : ∀ r < 666, r.Prime → r ^ 2 ∣ 443520 → r ≤ 3 := by decide +kernel
  have h1 := key q hlt hq h
  have h2 := hq.two_le
  omega

end CFSG
