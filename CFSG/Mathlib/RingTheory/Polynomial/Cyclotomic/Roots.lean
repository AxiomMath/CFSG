module

public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.PropLemmas
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Polynomial.Cyclotomic.Roots`

Lemmas about notions from `Mathlib.RingTheory.Polynomial.Cyclotomic.Roots` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Polynomial in
theorem irreducible_cyclotomic_five : Irreducible (cyclotomic 5 (ZMod 2)) := by
  have hn : ¬ (2 : ℕ) ∣ 5 := by norm_num
  refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := 2) hn dvd_rfl ?_
  rw [natDegree_cyclotomic]
  have : orderOf (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 5)) = 4 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨?_, fun m hm1 hm2 => ?_⟩
    · decide
    · interval_cases m <;> decide
  rw [this, Nat.totient_prime (by decide : Nat.Prime 5)]

open Polynomial in
theorem irreducible_cyclotomic_nine : Irreducible (cyclotomic 9 (ZMod 2)) := by
  have hpn : ¬ 2 ∣ 9 := by norm_num
  refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hpn dvd_rfl ?_
  rw [natDegree_cyclotomic]
  have h6 : orderOf (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 9)) = 6 := by
    rw [orderOf_eq_iff (by norm_num)]
    exact ⟨by decide, by decide⟩
  rw [h6]
  decide

end CFSG
