module

public import Mathlib.Algebra.Ring.Int.Parity

/-!
# Supplementary lemmas for `Mathlib.Algebra.Ring.Units`

Lemmas about notions from `Mathlib.Algebra.Ring.Units` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {R : Type*} [CommRing R]

theorem units_neg_one_zpow (z : ℤ) :
    (((-1 : Rˣ) ^ z : Rˣ) : R) = (-1 : R) ^ (z.natAbs % 2) := by
  rcases Int.even_or_odd z with h | h
  · rw [h.neg_one_zpow, Units.val_one]
    have : z.natAbs % 2 = 0 := by
      obtain ⟨k, rfl⟩ := h
      omega
    rw [this, pow_zero]
  · rw [h.neg_one_zpow, Units.val_neg, Units.val_one]
    have : z.natAbs % 2 = 1 := by
      obtain ⟨k, rfl⟩ := h
      omega
    rw [this, pow_one]

end

end CFSG
