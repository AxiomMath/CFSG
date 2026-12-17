module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Lemmas
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Supplementary lemmas for `Mathlib.Logic.Godel.GodelBetaFunction`

Lemmas about notions from `Mathlib.Logic.Godel.GodelBetaFunction` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem tbjA_le_card_of_pow_le {p r n : ℕ} (hp : p.Prime) {I : Finset (Fin r)}
    (hI : I.card ≤ r) (h : p ^ (n + (r - I.card)) ≤ p ^ r) : n ≤ I.card := by
  have h' := (Nat.pow_le_pow_iff_right hp.one_lt).mp h
  omega

end CFSG
