module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Parity
public import Init.Core
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Supplementary lemmas for `Mathlib.Algebra.Field.Opposite`

Lemmas about notions from `Mathlib.Algebra.Field.Opposite` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {K : Type} [Field K]

theorem eq_one_of_sq_eq_one_of_pow_odd {p : ℕ} (hpodd : Odd p) {b : K} (h2 : b ^ 2 = 1) (hp : b ^ p = 1) :
    b = 1 := by
  obtain ⟨k, hk⟩ := hpodd
  have h3 : b ^ p = b := by rw [hk, pow_succ, pow_mul, h2, one_pow, one_mul]
  exact h3.symm.trans hp

end

section

section

variable {Ω : Type} [Field Ω] [CharP Ω 2]

omit [CharP Ω 2] in
theorem pow_two_pow_add_one_eq_one {ω : Ωˣ} {n : ℕ} (hω3 : ω ^ 3 = 1) (hn : Odd n) :
    ω ^ (2 ^ n + 1) = 1 := by
  obtain ⟨k, hk⟩ := Odd.nat_add_dvd_pow_add_pow 2 1 hn
  rw [one_pow] at hk
  rw [hk, pow_mul, hω3, one_pow]

end

end

end CFSG
