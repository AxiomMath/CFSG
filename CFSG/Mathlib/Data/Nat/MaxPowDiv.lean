module

public import Init.Core
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Mathlib.Data.Nat.PadicValNat

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.MaxPowDiv`

Lemmas about notions from `Mathlib.Data.Nat.MaxPowDiv` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

/-- A number prime to `p` dividing `n` divides the `p`-free part of `n`. -/
theorem divMaxPow_dvd_of_coprime_dvd
    (p m n : ℕ) (hcop : Nat.Coprime p m) (h : m ∣ n) :
    m ∣ n.divMaxPow p := by
  have hdecomp := Nat.pow_multiplicity_mul_divMaxPow p n
  rw [← hdecomp] at h
  have hcop' : Nat.Coprime m (p ^ multiplicity p n) :=
    hcop.symm.pow_right (multiplicity p n)
  rw [mul_comm] at h
  exact hcop'.dvd_of_dvd_mul_right h

end CFSG
