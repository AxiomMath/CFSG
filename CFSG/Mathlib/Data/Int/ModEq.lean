module

public import Mathlib.FieldTheory.Finite.Basic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.Data.Int.ModEq`

Lemmas about notions from `Mathlib.Data.Int.ModEq` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem add_one_le_left_of_modEq_one {m u : ℤ} (hu : 1 < u) (hmod : u ≡ 1 [ZMOD m]) :
    m + 1 ≤ u := by
  have hdvd : m ∣ u - 1 := hmod.symm.dvd
  have := Int.le_of_dvd (by omega : (0:ℤ) < u - 1) hdvd
  omega

theorem exists_eps (q : ℕ) (hq : Odd q) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ((q : ℤ) ≡ ε [ZMOD 4]) := by
  obtain ⟨m, hm⟩ := hq
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨1, Or.inl rfl, by unfold Int.ModEq; omega⟩
  · exact ⟨-1, Or.inr rfl, by unfold Int.ModEq; omega⟩

theorem exists_eps_mod_four_of_odd {q : ℕ} (hq : Odd q) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (q : ℤ) ≡ ε [ZMOD 4] := by
  obtain ⟨k, hk⟩ := hq
  by_cases h : k % 2 = 0
  · refine ⟨1, Or.inl rfl, ?_⟩
    unfold Int.ModEq
    omega
  · refine ⟨-1, Or.inr rfl, ?_⟩
    unfold Int.ModEq
    omega

theorem modEq_one_of_dvd {p q : ℕ} (hq : 1 ≤ q) (h : p ∣ q - 1) : (q : ℤ) ≡ 1 [ZMOD p] := by
  rw [Int.modEq_iff_dvd]
  have e : (1 - (q : ℤ)) = -((q - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hq]
    push_cast
    ring
  rw [e, dvd_neg]
  exact_mod_cast h

theorem modEq_one_of_pow_odd {j N t : ℕ} (hN : Odd N)
    (h : j ^ N ≡ 1 [MOD 2 ^ t]) : j ≡ 1 [MOD 2 ^ t] := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [Nat.modEq_one]
  have hcop : Nat.Coprime (j ^ N) (2 ^ t) := by
    have := h.gcd_eq
    simpa [Nat.Coprime] using this
  have hcopj : Nat.Coprime j (2 ^ t) := (Nat.coprime_pow_left_iff hN.pos j _).1 hcop
  have h2 : j ^ Nat.totient (2 ^ t) ≡ 1 [MOD 2 ^ t] := Nat.ModEq.pow_totient hcopj
  rw [Nat.totient_prime_pow Nat.prime_two ht] at h2
  simp only [Nat.add_one_sub_one, mul_one] at h2
  have hx1 : (j : ZMod (2 ^ t)) ^ N = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    simpa using this
  have hx2 : (j : ZMod (2 ^ t)) ^ (2 ^ (t - 1)) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
    simpa using this
  have hg : Nat.gcd N (2 ^ (t - 1)) = 1 :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hN)
  have := pow_gcd_eq_one.2 ⟨hx1, hx2⟩
  rw [hg, pow_one] at this
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using this)

theorem zmod_of_dvd_two_pow_add_one {p n : ℕ} (h : p ∣ 2 ^ n + 1) :
    (2 : ℤ) ^ n ≡ -1 [ZMOD (p : ℤ)] :=
  (Int.modEq_iff_dvd.mpr (by simpa using Int.natCast_dvd_natCast.mpr h)).symm

section

theorem dvd_of_cong {m p : ℕ} (h : (2 : ℤ) ^ m ≡ -1 [ZMOD (p : ℤ)]) : p ∣ 2 ^ m + 1 := by
  have h1 := Int.ModEq.dvd h.symm
  have h2 : (((2 ^ m + 1 : ℕ)) : ℤ) = (2 : ℤ) ^ m - -1 := by push_cast; ring
  exact Int.natCast_dvd_natCast.1 (h2 ▸ h1)

theorem zpow_eq_zpow_of_modEq {M : Type*} [Group M] {x : M} {n : ℕ} (hx : x ^ n = 1)
    {a b : ℤ} (hab : a ≡ b [ZMOD (n : ℤ)]) : x ^ a = x ^ b := by
  rw [zpow_eq_zpow_iff_modEq]
  have hd : (orderOf x : ℤ) ∣ (n : ℤ) := by
    exact_mod_cast orderOf_dvd_of_pow_eq_one hx
  exact Int.modEq_of_dvd (hd.trans hab.dvd)

end

end CFSG
