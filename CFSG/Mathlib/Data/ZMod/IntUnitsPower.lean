module

public import Mathlib.Data.ZMod.IntUnitsPower
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Tactic.NormNum.Basic

/-!
# Supplementary lemmas for `Mathlib.Data.ZMod.IntUnitsPower`

Lemmas about notions from `Mathlib.Data.ZMod.IntUnitsPower` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem units_eq_one_of_pow_odd {u : ℤˣ} {k : ℕ} (hk : Odd k) (h : u ^ k = 1) : u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · rw [hk.neg_one_pow] at h
    exact absurd h (by decide)

section

lemma neg_one_pow_units_of_even {m : ℕ} (h : Even m) : (-1 : ℤˣ) ^ m = 1 := by
  obtain ⟨k, hk⟩ := h
  rw [hk, ← two_mul, pow_mul]
  norm_num

end

end CFSG
