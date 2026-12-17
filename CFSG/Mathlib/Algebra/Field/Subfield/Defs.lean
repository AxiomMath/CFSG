module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.Algebra.Field.Subfield.Defs`

Lemmas about notions from `Mathlib.Algebra.Field.Subfield.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {K : Type} [Field K]

theorem pi_single_mem {k : Subfield K} {n : ℕ} (j i : Fin n) {c : K} (hc : c ∈ k) :
    (Pi.single j c : Fin n → K) i ∈ k := by
  rcases eq_or_ne i j with rfl | h
  · simpa using hc
  · rw [Pi.single_eq_of_ne h]
    exact k.zero_mem

end

section

section

variable {K : Type} [Field K]

theorem cast_ne_zero_of_abs_eq_one {z : ℤ} (h : |z| = 1) : (z : K) ≠ 0 := by
  rcases (abs_eq zero_le_one).1 h with rfl | rfl <;> simp

end

end

end CFSG
