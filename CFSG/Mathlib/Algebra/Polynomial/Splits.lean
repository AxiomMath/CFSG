module

public import Init.Core
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Mathlib.FieldTheory.KummerExtension

/-!
# Supplementary lemmas for `Mathlib.Algebra.Polynomial.Splits`

Lemmas about notions from `Mathlib.Algebra.Polynomial.Splits` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma splits_X_pow_three_sub_C {L : Type} [Field L] {c p ω : L}
    (hω3 : ω ^ 3 = 1) (hωne : ω ≠ 1) (hp3 : p ^ 3 = c) :
    (Polynomial.X ^ 3 - Polynomial.C c : Polynomial L).Splits := by
  have hζ : IsPrimitiveRoot ω 3 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have h : orderOf ω ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hω3
    rcases Nat.prime_three.eq_one_or_self_of_dvd (orderOf ω) h with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hωne
    · exact h3
  exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ hp3

end CFSG
