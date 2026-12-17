module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.ChineseRemainder`

Lemmas about notions from `Mathlib.Data.Nat.ChineseRemainder` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

public theorem sum_range_pow_modEq_card
    {p q r : ℕ} (hpmod : p ≡ 1 [MOD r]) :
    (∑ i ∈ Finset.range q, p ^ i) ≡ q [MOD r] := by
  induction q with
  | zero =>
      simp [Nat.ModEq]
  | succ q ih =>
      rw [Finset.sum_range_succ]
      have hpow : p ^ q ≡ 1 ^ q [MOD r] := Nat.ModEq.pow q hpmod
      have hpow1 : p ^ q ≡ 1 [MOD r] := by
        simpa using hpow
      simpa [Nat.succ_eq_add_one] using ih.add hpow1

end CFSG
