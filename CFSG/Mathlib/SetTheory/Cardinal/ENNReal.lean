module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Supplementary lemmas for `Mathlib.SetTheory.Cardinal.ENNReal`

Lemmas about notions from `Mathlib.SetTheory.Cardinal.ENNReal` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

theorem frobenius_algebraMap {K Ω : Type} [Field K] [Finite K] [Field Ω] [Algebra K Ω]
    {Fr : Ω →+* Ω} (hFr : ∀ c, Fr c = c ^ Nat.card K) (c : K) :
    Fr (algebraMap K Ω c) = algebraMap K Ω c := by
  rw [hFr, ← map_pow]
  have hpow : c ^ Nat.card K = c := by
    have : Fintype K := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card c
  rw [hpow]

theorem natCast_three_ne_zero {K L : Type} [Field K] [Finite K] [Field L] [Algebra K L]
    (h : ¬ 3 ∣ Nat.card K) : ((3 : ℕ) : L) ≠ 0 := by
  intro h0
  have hK0 : ((3 : ℕ) : K) = 0 := by
    rw [← map_natCast (algebraMap K L)] at h0
    exact (map_eq_zero_iff _ (algebraMap K L).injective).1 h0
  have hdvd : ringChar K ∣ 3 := (ringChar.spec K 3).1 hK0
  have := ringChar.charP K
  have : Fintype K := Fintype.ofFinite K
  have hne : ringChar K ≠ 0 := CharP.char_ne_zero_of_finite K (ringChar K)
  have hp : (ringChar K).Prime := (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hne
  have h3 : ringChar K = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hdvd
  obtain ⟨n, -, hcard⟩ := FiniteField.card K (ringChar K)
  apply h
  rw [Nat.card_eq_fintype_card, hcard, h3]
  exact dvd_pow_self 3 n.ne_zero

lemma theta_sigma_algebraMap {K k : Type} [Field K] [Field k] [Algebra k K]
    {n : ℕ} (hk : Nat.card k = 2 ^ n) (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ 2 ^ n) (x : k) :
    σ (algebraMap k K x) = algebraMap k K x := by
  have : Finite k := Nat.finite_of_card_ne_zero (by rw [hk]; positivity)
  have : Fintype k := Fintype.ofFinite k
  rw [hσ, ← map_pow,
    show x ^ 2 ^ n = x by rw [← hk, Nat.card_eq_fintype_card, FiniteField.pow_card]]

theorem triD4Line_exists_algebraMap_of_pow_three (k K : Type) [Field k] [Field K] [Algebra k K]
    [Finite K] (h3 : 3 ∣ Nat.card k - 1) (c : K) (hc : c ^ 3 = 1) :
    ∃ a : k, algebraMap k K a = c := by
  have : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card' (G := kˣ) 3 (by rwa [Nat.card_units])
  have hprim : IsPrimitiveRoot (ω : k) 3 :=
    IsPrimitiveRoot.coe_units_iff.mpr (hω ▸ IsPrimitiveRoot.orderOf ω)
  obtain ⟨i, -, hi⟩ :=
    (hprim.map_of_injective (algebraMap k K).injective).eq_pow_of_pow_eq_one hc
  exact ⟨(ω : k) ^ i, by rw [map_pow, hi]⟩

end

end CFSG
