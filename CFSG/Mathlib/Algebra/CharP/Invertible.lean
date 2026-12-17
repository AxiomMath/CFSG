module

public import Mathlib.Algebra.CharP.Pi
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.FieldTheory.Finite.Basic
import CFSG.Shared.Mathlib.Algebra.CharP.Two

/-!
# Supplementary lemmas for `Mathlib.Algebra.CharP.Invertible`

Lemmas about notions from `Mathlib.Algebra.CharP.Invertible` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

/-- In characteristic two, a nonzero root of `X^2 + alpha X + 1` satisfies
`alpha = beta + beta⁻¹`. -/
public theorem alpha_eq_beta_add_inv_of_characteristic_root
    {E : Type*} [Field E] [CharP E 2] {alpha beta : E}
    (hbeta : beta ≠ 0)
    (hroot : beta ^ 2 + alpha * beta + 1 = 0) :
    alpha = beta + beta⁻¹ := by
  have hsum : beta ^ 2 + alpha * beta = 1 := by
    exact CharTwo.add_eq_zero.mp (by simpa [add_assoc] using hroot)
  have hmul : alpha * beta = beta ^ 2 + 1 := by
    rw [← hsum]
    rw [CharTwo.add_cancel_left]
  calc
    alpha = (alpha * beta) * beta⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hbeta, mul_one]
    _ = (beta ^ 2 + 1) * beta⁻¹ := by rw [hmul]
    _ = beta + beta⁻¹ := by
      field_simp [hbeta]

theorem cube_eq_one_imp_eq_one_charThree {K : Type*} [Field K] [CharP K 3] {x : K}
    (h : x ^ 3 = 1) : x = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : (x - 1) ^ 3 = 0 := by rw [sub_pow_char, one_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h1)

theorem eq_one_of_pow_four {F : Type*} [Field F] [CharP F 2] {μ : F} (hμ : μ ^ 4 = 1) :
    μ = 1 := by
  have hc2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h1 : (μ ^ 2 - 1) ^ 2 = 0 := by linear_combination hμ - (μ ^ 2 - 1) * hc2
  have h2 : μ ^ 2 = 1 := sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h1)
  have h3 : (μ - 1) ^ 2 = 0 := by linear_combination h2 - (μ - 1) * hc2
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h3)

theorem eq_one_of_pow_three_eq_one_of_charP {K : Type} [Field K] [CharP K 3] {r : K} (hr : r ^ 3 = 1) :
    r = 1 := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h : (r - 1) ^ 3 = 0 := by linear_combination hr - (r ^ 2 - r) * h3
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)

theorem even_of_neg_one_zpow_eq_one {F : Type} [Field F] (hF : ringChar F ≠ 2) {n : ℤ}
    (h : (-1 : Fˣ) ^ n = 1) : Even n := by
  rcases Int.even_or_odd n with he | ho
  · exact he
  · exfalso
    rw [ho.neg_one_zpow] at h
    exact Ring.neg_one_ne_one_of_char_ne_two hF (by simpa using congrArg Units.val h)

theorem frob_pow_injective {K : Type*} [Field K] [CharP K 2] (m : ℕ) {x y : K}
    (h : x ^ (2 ^ m) = y ^ (2 ^ m)) : x = y := by
  have h1 : (x - y) ^ (2 ^ m) = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (by positivity) |>.mp h1)

theorem ggTw_cast_three_ne_zero {K : Type} [Field K] [CharP K 2] : ((3 : ℕ) : K) ≠ 0 := by
  intro hzero
  have h := (CharP.cast_eq_zero_iff K 2 3).mp hzero
  omega

theorem kl3cl_two_ne_zero {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p] (hp2 : p ≠ 2) :
    (2 : K) ≠ 0 := by
  intro h
  have h3 : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).1 (by exact_mod_cast h)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h3)

theorem mul_self_ne_one_of_ne_one {K : Type*} [Field K] [CharP K 2] {c : K} (hc : c ≠ 1) : c * c ≠ 1 := by
  intro h
  apply hc
  have h' : (c - 1) ^ 2 = 0 := by
    linear_combination h + (1 - c) * (CharP.cast_eq_zero K 2)
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h')

theorem multiplicative_pow_char {F : Type} [Field F] {p : ℕ} [CharP F p] (a : Multiplicative F) :
    a ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  simp [toAdd_pow, nsmul_eq_mul, CharP.cast_eq_zero]

theorem natCast_ne_zero_of_charTwo {K : Type} [Field K] [CharP K 2] {m : ℕ} (hm : m % 2 = 1) :
    (m : K) ≠ 0 := fun h => by
  have := (CharP.cast_eq_zero_iff K 2 m).mp h
  omega

theorem od_three_ne_zero_of_charP {K : Type} [Field K] {r : ℕ} [CharP K r] (hr : r.Prime)
    (hr3 : r ≠ 3) : (3 : K) ≠ 0 := fun h =>
  hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1
    ((CharP.cast_eq_zero_iff K r 3).1 (by exact_mod_cast h)))

theorem pth_power_of_pow_coprime {K : Type} [Field K] {p : ℕ} (hp : p.Prime) {β s : K}
    (hβ : β ≠ 0) {b : ℕ} (hb : ¬ p ∣ b) (hs : β ^ b = s ^ p) : ∃ t : K, t ^ p = β := by
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hb).symm hp.one_lt
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b * m = p * k + 1 :=
    ⟨b * m / p, by have h1 := Nat.div_add_mod (b * m) p; rw [hm] at h1; exact h1.symm⟩
  have hpow : β ^ (b * m) = (s ^ m) ^ p := by
    rw [pow_mul, hs, ← pow_mul, ← pow_mul, mul_comm]
  have hpow2 : β ^ (b * m) = (β ^ k) ^ p * β := by
    rw [hk, pow_succ, pow_mul']
  have key : (β ^ k) ^ p * β = (s ^ m) ^ p := hpow2.symm.trans hpow
  have hne : (β ^ k) ^ p ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hβ)
  refine ⟨s ^ m * (β ^ k)⁻¹, ?_⟩
  rw [mul_pow, inv_pow, ← key, mul_comm ((β ^ k) ^ p) β, mul_assoc, mul_inv_cancel₀ hne,
    mul_one]

theorem ringChar_ne_two {F : Type*} [Field F] (h : (2 : F) ≠ 0) :
    ringChar F ≠ 2 := by
  intro h2
  apply h
  have h0 := ringChar.Nat.cast_ringChar (R := F)
  rw [h2] at h0
  exact_mod_cast h0

theorem sign_eq_one {R : Type} [Field R] [CharP R 2] {ε : R} (h : ε = 1 ∨ ε = -1) : ε = 1 := by
  rcases h with h | h
  · exact h
  · rw [h, CharTwo.neg_eq]

theorem three_ne_zero_of_charP {F : Type} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    (hp3 : p ≠ 3) : (3 : F) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff F p 3).mp (by exact_mod_cast h)
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp hdvd)

theorem three_ne_zero_of_ringChar {L : Type} [Field L] (h : ringChar L ≠ 3) :
    (3 : L) ≠ 0 := by
  intro h0
  have h1 : ringChar L ∣ 3 := (CharP.cast_eq_zero_iff L (ringChar L) 3).1 (by exact_mod_cast h0)
  rcases CharP.char_is_prime_or_zero L (ringChar L) with hp | hp
  · exact h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h1)
  · rw [hp] at h1
    exact absurd (Nat.eq_zero_of_zero_dvd h1) (by norm_num)

lemma two_eq_zero_F (K : Type) [Field K] [CharP K 2] : (2 : K) = 0 := by
  exact_mod_cast CharP.cast_eq_zero K 2

theorem two_ne_zero_of_charP_odd {K : Type} [Field K] {r : ℕ} [CharP K r] (hr : r.Prime)
    (hr2 : r ≠ 2) : (2 : K) ≠ 0 := fun h =>
  hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1
    ((CharP.cast_eq_zero_iff K r 2).1 (by exact_mod_cast h)))

theorem two_ne_zero_of_charP_three {K : Type*} [Field K] [CharP K 3] : (2 : K) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K 3] at h'
  norm_num at h'

theorem unit_eq_one_of_pow_two {F : Type*} [Field F] [CharP F 2] {u : Fˣ} {k : ℕ}
    (h : u ^ 2 ^ k = 1) : u = 1 := by
  have h1 : ((u : F) - 1) ^ 2 ^ k = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [sub_pow_char_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, one_pow, sub_self]
  have := pow_eq_zero_iff (pow_ne_zero k two_ne_zero) |>.mp h1
  exact Units.ext (sub_eq_zero.mp this)

theorem unit_ne_one_sq {K : Type} [Field K] [CharP K 2] {μ : Kˣ} (hμ : μ ≠ 1) :
    (μ : K) ^ 2 ≠ 1 := by
  intro h2
  apply hμ
  have h22 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h3 : ((μ : K) + 1) ^ 2 = 0 := by linear_combination h2 + ((μ : K) + 1) * h22
  have h4 : (μ : K) + 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h3
  ext
  rw [Units.val_one, ← CharTwo.neg_eq (1 : K), ← sub_eq_zero, sub_neg_eq_add, h4]

theorem units_neg_one_ne_one {F : Type} [Field F] (hF : ringChar F ≠ 2) : (-1 : Fˣ) ≠ 1 :=
  fun h => Ring.neg_one_ne_one_of_char_ne_two hF (by simpa using congrArg Units.val h)

section

open Matrix
variable {F : Type*} [Field F] [CharP F 2]

theorem sq_eq_sq_char_two {a b : F} (h : a ^ 2 = b ^ 2) : a = b := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h3 : (a - b) ^ 2 = 0 := by linear_combination h + (b ^ 2 - a * b) * h2
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)

end

section

open Matrix
variable {F : Type} [Field F]

theorem eq_one_of_pow_two_pow [CharP F 2] {c : F} {n : ℕ} (h : c ^ 2 ^ n = 1) : c = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : (c - 1) ^ 2 ^ n = 0 := by rw [sub_pow_char_pow, h, one_pow, sub_self]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by positivity)).mp h1)

end

section

open Matrix
variable {F : Type} [Field F] [CharP F 2]

theorem unit_sq_eq_one {c : Fˣ} (h : c * c = 1) : c = 1 := by
  have h' : (c : F) * c = 1 := by simpa using congrArg Units.val h
  have h2 : (c : F) = 1 := by
    rcases mul_self_eq_one_iff.1 h' with h1 | h1
    · exact h1
    · rw [h1]
      exact CharTwo.neg_eq 1
  exact Units.ext h2

end

section

open Matrix
variable {F : Type} [Field F] [CharP F 3]

variable (F) in
theorem three_eq_zero' : (3 : F) = 0 := by
  exact_mod_cast CharP.cast_eq_zero F 3

theorem two_ne_zero_of_charThree : (2 : F) ≠ 0 := by
  intro h
  have h1 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff F 3] at h1
  omega

end

section

open Matrix
variable {F : Type} [Field F] [CharP F 5]

theorem two_ne_zero_F : (2 : F) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff F 5] at this
  omega

end

section

open Matrix
variable {F : Type} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)

end

section

open Matrix
variable {F : Type} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] in
theorem sq_add_char2 (x y : F) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := CharTwo.add_sq x y

end

section

open Matrix
variable {K : Type*} [Field K] [CharP K 2]

end

section

open Matrix
variable {K : Type} [Field K]

theorem eq_one_of_pow_four_eq_one [CharP K 2] {c : K} (h : c ^ 4 = 1) : c = 1 := by
  have h2 : (c ^ 2) ^ 2 = 1 ^ 2 := by rw [← pow_mul, one_pow]; exact h
  have h1 : c ^ 2 = 1 ^ 2 := by rw [CharTwo.sq_inj.1 h2, one_pow]
  exact CharTwo.sq_inj.1 h1

end

section

open Matrix
variable {K : Type} [Field K] [CharP K 2] {ω : K} (hω : ω ^ 2 + ω + 1 = 0)

include hω in
theorem omega_ne_one : ω ≠ 1 := by
  intro h
  rw [h] at hω
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have : (1 : K) = 0 := by linear_combination hω - h2
  exact one_ne_zero this

end

section

open Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

end

section

open Matrix
variable {K : Type} [Field K] {m : ℕ}

end

section

open Matrix
variable {p : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]

theorem two_ne_zero_of_char (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h0
  have h1 : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by exact_mod_cast h0)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h1)

end

section

open Matrix
variable {r : ℕ} {K : Type} [Field K] [CharP K 2]

theorem add_self_vec (x : Fin r ⊕ Fin r → K) : x + x = 0 := by
  funext i
  simp [CharTwo.add_self_eq_zero]

end

section

open Matrix Polynomial
variable {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

theorem sl2c_two_ne_zero_of_ne_two (hp2 : p ≠ 2) : (2 : F) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff F p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h')

end

section

open Matrix Polynomial
variable {K : Type} [Field K] [CharP K 2] (a : ℕ)

theorem add_pow_two_pow (x y : K) : (x + y) ^ 2 ^ a = x ^ 2 ^ a + y ^ 2 ^ a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char_pow x y 2 a

end

section

open Polynomial
variable {F : Type} [Field F]

theorem eq_of_add_eq_zero_char_two [CharP F 2] {a b : F} (h : a + b = 0) : a = b := by
  rw [eq_neg_of_add_eq_zero_left h, CharTwo.neg_eq]

end

section

open Polynomial
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
theorem frob_add (x y : K) (m : ℕ) : (x + y) ^ 2 ^ m = x ^ 2 ^ m + y ^ 2 ^ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char_pow x y 2 m

end

section

open Polynomial
variable {L : Type} [Field L]

theorem add_pow_four_of_charTwo [CharP L 2] (a b : L) : (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
  have := add_pow_char_pow (R := L) a b 2 2
  norm_num at this
  exact this

end

section

open Polynomial Module
variable {K : Type*} [Field K] {m : ℕ}

theorem natCast_eq_one_of_odd [CharP K 2] {m : ℕ} (hm : Odd m) : (m : K) = 1 := by
  obtain ⟨k, rfl⟩ := hm
  push_cast
  rw [CharTwo.two_eq_zero, zero_mul, zero_add]

end

section

open Subgroup
variable {F : Type} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]

omit [Finite F] [Fact p.Prime] in
theorem two_ne_zero_of_uni (hp2 : p ≠ 2) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero (by rw [ringChar.eq F p]; exact hp2)

end

section

open Subgroup Matrix
variable {F : Type} [Field F] [CharP F 2]

theorem units_ne_inv_of_ne_one {κ : Fˣ} (hκ : κ ≠ 1) : (κ : F) ≠ ((κ⁻¹ : Fˣ) : F) := by
  intro h
  have h2 : (κ : F) * κ = 1 := by
    calc (κ : F) * κ = κ * ((κ⁻¹ : Fˣ) : F) := by rw [← h]
      _ = 1 := by simp
  apply hκ
  apply Units.ext
  have h3 : ((κ : F) - 1) ^ 2 = 0 := by
    linear_combination h2 + (1 - (κ : F)) * CharTwo.two_eq_zero (R := F)
  rw [Units.val_one]
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.mp h3)

end

section

open Subgroup Matrix
variable {K : Type} [Field K] [CharP K 2]

theorem one_add_one_eq_zero : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1

end

section

open scoped Kronecker
variable {K : Type} [Field K] [CharP K 2]

set_option autoImplicit false in
theorem pow_three_eq_one_of_pow_six {c : K} (hc : c ^ 6 = 1) : c ^ 3 = 1 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h : (c ^ 3 - 1) ^ 2 = 0 := by linear_combination hc - (c ^ 3) * h2 + h2
  exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h)

end

section

open scoped Matrix
open scoped commutatorElement
variable {F : Type*} [Field F] [CharP F 2]

theorem one_add_one_F : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero (1 : F)

end

section

open scoped Matrix
variable {F : Type} [Field F] [Finite F] [CharP F 2]

omit [Finite F] in
theorem eq_of_sq_eq_sq {x y : F} (h : x ^ 2 = y ^ 2) : x = y := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h0 : (x - y) ^ 2 = 0 := by linear_combination h + (y * (y - x)) * h2
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)

end

section

open scoped Matrix
variable {K : Type*} [Field K]

theorem eq_of_mul_self_eq_mul_self [CharP K 2] {u v : K} (h : u * u = v * v) : u = v := by
  have h2 : (u - v) ^ 2 = 0 := by
    have : (2 : K) = 0 := CharTwo.two_eq_zero
    linear_combination h + (v * v - u * v) * this
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2)

end

section

open scoped Matrix
variable {K : Type} [Field K] [CharP K 2] {ω : K}

theorem omega_sq_ne_one (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 2 ≠ 1 := by
  intro h
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h0 : ω = 0 := by linear_combination hω - h - h2
  rw [h0] at h
  norm_num at h

end

section

open scoped Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
theorem ffVec_add_self (v : Fin 2 → K) : v + v = 0 :=
  funext fun _ => CharTwo.add_self_eq_zero _

omit [Finite K] in
theorem mul_self_ne_one {ν : K} (hν : ν ≠ 1) : ν * ν ≠ 1 := fun h => hν (by
  have h1 : (ν - 1) * (ν - 1) = 0 := by
    linear_combination h - (ν - 1) * CharTwo.two_eq_zero (R := K)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp h1))

omit [Finite K] in
theorem odd_nsmul_eq {p : ℕ} (hp : Odd p) (y : Fin 3 → K) : p • y = y := by
  obtain ⟨m, rfl⟩ := hp
  rw [add_smul, one_smul, mul_comm, mul_smul, two_smul, CharTwo.add_self_eq_zero, smul_zero,
    zero_add]

end

section

open scoped Pointwise
variable {F : Type} [Field F] [CharP F 2]

end

section

open scoped Pointwise
variable {K : Type} [Field K]

theorem neg_one_zpow_eq_one_iff (hK : ringChar K ≠ 2) (n : ℤ) :
    (-1 : Kˣ) ^ n = 1 ↔ Even n := by
  rcases Int.even_or_odd n with he | ho
  · exact iff_of_true he.neg_one_zpow he
  · refine iff_of_false ?_ (Int.not_even_iff_odd.2 ho)
    rw [ho.neg_one_zpow]
    intro h1
    exact Ring.neg_one_ne_one_of_char_ne_two hK (by simpa using congrArg Units.val h1)

theorem units_eq_one_of_sq_eq_one [CharP K 2] {u : Kˣ} (h : u ^ 2 = 1) : u = 1 :=
  Units.ext (CharTwo.sq_injective (by simpa using congrArg Units.val h))

end

section

open scoped Pointwise commutatorElement
variable {K : Type} [Field K]

theorem cast_ne_zero_of_odd [CharP K 2] {m : ℕ} (hm : Odd m) : (m : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K 2]
  exact fun h2 => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h2)

end

section

open scoped commutatorElement
open Module
variable {ι : Type} {K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharP K 2]

omit [Fintype ι] [DecidableEq ι] in
theorem pd_add_self (v : ι → K) : v + v = 0 := by
  rw [← two_smul K v, CharTwo.two_eq_zero, zero_smul]

end

section

open scoped commutatorElement
variable {F : Type} [Field F]

theorem add_one_ne_zero_of_ne_one [CharP F 2] {δ : F} (hδ : δ ≠ 1) : δ + 1 ≠ 0 := by
  intro h
  apply hδ
  rw [eq_neg_of_add_eq_zero_left h, CharTwo.neg_eq]

end

section

open scoped commutatorElement
variable {F : Type} [Field F] [CharP F 2]

theorem five_eq_one : (5 : F) = 1 := by
  have h := CharTwo.two_eq_zero (R := F)
  linear_combination 2 * h

theorem four_eq_zero : (4 : F) = 0 := by
  have h := CharTwo.two_eq_zero (R := F)
  linear_combination 2 * h

end

section

open scoped commutatorElement
variable {F : Type} [Field F] [Finite F] [CharP F 2]

omit [Finite F] in
theorem sq_ne_one_of_ne_one {s : F} (hs : s ≠ 1) : s ^ 2 ≠ 1 := fun h =>
  hs (CharTwo.sq_injective (h.trans (one_pow 2).symm))

end

section

open scoped commutatorElement
variable {K : Type*} [Field K] [CharP K 2]

theorem four_neg (a : K) : -a = a :=
  CharTwo.neg_eq a

end

section

open scoped commutatorElement
variable {K : Type} [Field K]

theorem intCast_eq_one_of_charTwo [CharP K 2] {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : ((ε : ℤ) : K) = 1 := by
  rcases hε with rfl | rfl <;> simp [CharTwo.neg_eq]

theorem intCast_eq_one_of_natAbs [CharP K 2] {z : ℤ} (hz : z.natAbs = 1) : (z : K) = 1 := by
  rcases Int.natAbs_eq_iff.1 hz with rfl | rfl <;> simp [CharTwo.neg_eq]

omit [Field K] in
theorem unit_eq_one_of_sq_eq_one [Field K] [CharP K 2] {l : Kˣ} (h : (l : K) ^ 2 = 1) :
    l = 1 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h3 : ((l : K) - 1) ^ 2 = 0 := by linear_combination h + (1 - (l : K)) * h2
  exact Units.ext (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3))

end

section

variable {E : Type*} [Field E] [CharP E 2]

theorem eq_of_add_eq_zero {a b : E} (h : a + b = 0) : b = a := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination h - a * h2

end

section

variable {F : Type*} [Field F] {n : ℕ}

theorem add_self_of_char_two [CharP F 2] (v : Fin n → F) : v + v = 0 := by
  ext i
  simp [CharTwo.add_self_eq_zero]

end

section

variable {F : Type} [Field F]

end

section

variable {F : Type} [Field F] [CharP F 2]

theorem eq_one_of_sq_eq_one {x : F} (h : x ^ 2 = 1) : x = 1 :=
  CharTwo.sq_inj.mp (h.trans (one_pow 2).symm)

theorem kpgl_add_self (c : Fin 3 → F) : c + c = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (c i)

end

section

variable {K : Type*} [Field K]

theorem eq_one_of_mul_self_charTwo [CharP K 2] {c : K} (h : c * c = 1) : c = 1 := by
  have h2 : (c - 1) * (c - 1) = 0 := by
    linear_combination h + (1 - c) * (CharTwo.two_eq_zero : (2 : K) = 0)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp h2)

end

section

variable {K : Type*} [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
theorem gmb_eq_one_of_sq_eq_one {a : K} (ha : a ^ 2 = 1) : a = 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have : (a - 1) ^ 2 = 0 := by linear_combination ha - a * h2 + h2
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

end

section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

end

section

variable {K : Type} [Field K]

theorem intCast_eq_of_charTwo [CharP K 2] (z : ℤ) :
    (z : K) = if z % 2 = 0 then 0 else 1 := by
  split_ifs with h
  · exact (CharP.intCast_eq_zero_iff K 2 z).2 (Int.dvd_of_emod_eq_zero h)
  · have h1 : z % 2 = 1 := by omega
    have h2 : z = 2 * (z / 2) + 1 := by omega
    rw [h2]
    push_cast
    rw [CharTwo.two_eq_zero, zero_mul, zero_add]

set_option linter.unusedSectionVars false in
theorem neg_one_zpow_eq_one_iff_emod (hK2 : ringChar K ≠ 2) (n : ℤ) :
    (-1 : Kˣ) ^ n = 1 ↔ n % 2 = 0 := by
  rcases Int.even_or_odd n with he | ho
  · rw [he.neg_one_zpow]
    simp only [true_iff]
    exact Int.even_iff.1 he
  · rw [ho.neg_one_zpow]
    have hne : (-1 : Kˣ) ≠ 1 := fun h => Ring.neg_one_ne_one_of_char_ne_two hK2
      (by simpa using congrArg (fun u : Kˣ => (u : K)) h)
    have : n % 2 = 1 := Int.odd_iff.1 ho
    simp only [hne, false_iff]
    omega

end

section

variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
theorem units_eq_one_of_inv_eq {a : Kˣ} (h : a = a⁻¹) : a = 1 := by
  have h1 : (a : K) ^ 2 = 1 := by
    have := congrArg (fun x : Kˣ => (x : K) * (a : K)) h
    simp only [Units.inv_mul] at this
    rw [pow_two]
    exact this
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h3 : ((a : K) - 1) ^ 2 = 0 := by linear_combination h1 + (1 - (a : K)) * h2
  have h4 : (a : K) = 1 := sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h3)
  exact Units.ext h4

end

section

variable {L : Type} [Field L] [CharP L 2]

set_option linter.unusedSectionVars false in
theorem pow_two_pow_even {μ : Lˣ} (hμ : (μ : L) ^ 2 + μ + 1 = 0) {n : ℕ} (hn : Even n) :
    (μ : L) ^ 2 ^ n = (μ : L) := by
  have h3 : (μ : L) ^ 3 = 1 := by linear_combination ((μ : L) - 1) * hμ
  obtain ⟨k, rfl⟩ := hn
  have hmod : 2 ^ (k + k) % 3 = 1 := by
    rw [← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  rw [← Nat.div_add_mod (2 ^ (k + k)) 3, hmod, pow_add, pow_mul, h3, one_pow, one_mul, pow_one]

end

section

variable {k : Type} [Field k] [CharP k 2]

theorem eq_of_pow_two_pow_eq {x y : k} {r : ℕ} (h : x ^ 2 ^ r = y ^ 2 ^ r) : x = y := by
  have h1 : (x - y) ^ 2 ^ r = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero r two_ne_zero) |>.mp h1)

end

section

universe fieldUniverse

theorem bmSDU_traceZero_iff {F : Type} [Field F] [CharP F 2] (σ : F →+* F)
    (c : F) : c + σ c = 0 ↔ σ c = c := by
  constructor
  · intro h
    have h2 : σ c = -c := eq_neg_of_add_eq_zero_right h
    rw [h2, CharTwo.neg_eq]
  · intro h
    rw [h, ← two_mul]
    exact mul_eq_zero_of_left (CharP.cast_eq_zero F 2) c

theorem eq_of_add_eq_zero_of_charTwo {E : Type} [Field E] [CharP E 2] {a b : E} (hab : a + b = 0) : b = a := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at hab
  exact hab.symm

theorem fact_prime_of_charP_odd
    {F : Type*} [Field F] {p : ℕ} [CharP F p] (hpodd : Odd p) : Fact p.Prime := by
  refine ⟨?_⟩
  rcases CharP.char_is_prime_or_zero F p with hp | hp0
  · exact hp
  · exact False.elim (Nat.not_odd_zero (by simp [hp0] at hpodd))

theorem famComp_natCast_ne_zero_of_ringChar_ne {p : ℕ} (hp : p.Prime) {L : Type} [Field L]
    (h : ringChar L ≠ p) : ((p : ℕ) : L) ≠ 0 := by
  intro h'
  have hd : ringChar L ∣ p := (ringChar.spec L p).1 (by exact_mod_cast h')
  rcases (Nat.dvd_prime hp).1 hd with h'' | h''
  · exact CharP.ringChar_ne_one h''
  · exact h h''

theorem om9_seven_eq_one {K : Type} [Field K] [CharP K 2] : (7 : K) = 1 := by
  have := CharTwo.two_eq_zero (R := K)
  linear_combination 3 * this

theorem sk_eq_one_of_pow_two_pow {F : Type*} [Field F] [CharP F 2] {d : F} {k : ℕ}
    (h : d ^ 2 ^ k = 1) : d = 1 := by
  have h1 : (d - 1) ^ 2 ^ k = 0 := by
    rw [sub_pow_char_pow, h, one_pow, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (by positivity) |>.mp h1)

theorem spRS_single_add_self {K : Type} [Field K] [CharP K 2] {ι : Type}
    [DecidableEq ι] (x : ι) :
    ((Pi.single x (1 : K) : ι → K)) + (Pi.single x (1 : K) : ι → K) = 0 := by
  funext a
  simp [Pi.add_apply, CharTwo.add_self_eq_zero]

theorem sq_add_one_ne_zero {K : Type*} [Field K] [CharP K 2] {c : K} (hc : c ≠ 1) : c ^ 2 + 1 ≠ 0 := by
  intro h
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hsq : (c + 1) ^ 2 = 0 := by linear_combination h + c * h2
  have h3 : c + 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp hsq
  exact hc (by linear_combination h3 - h2)

lemma sq_eq_one_mult {Fq : Type} [Field Fq] [CharP Fq 2]
    (z : Multiplicative Fq) : z ^ 2 = 1 := by
  have hz : z = Multiplicative.ofAdd (Multiplicative.toAdd z) := (ofAdd_toAdd z).symm
  rw [hz, pow_two, ← ofAdd_add]
  have ht : Multiplicative.toAdd z + Multiplicative.toAdd z = 0 :=
    CharTwo.add_self_eq_zero (Multiplicative.toAdd z)
  rw [ht, ofAdd_zero]

theorem sq_eq_one_vec {K : Type} [Field K] [CharP K 2]
    (w : Multiplicative (Fin 3 → K)) : w ^ 2 = 1 := by
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective w
  have hx : x + x = 0 := by
    funext i
    exact CharTwo.add_self_eq_zero (x i)
  rw [pow_two]
  show Multiplicative.ofAdd x * Multiplicative.ofAdd x = 1
  rw [show Multiplicative.ofAdd x * Multiplicative.ofAdd x = Multiplicative.ofAdd (x + x)
    from rfl, hx]
  rfl

theorem two_eq_zero_k (k : Type*) [Field k] [CharP k 2] : (2 : k) = 0 := by
  exact_mod_cast CharP.cast_eq_zero k 2

theorem vec_add_self_charTwo {F : Type} [Field F] [CharP F 2] {n : ℕ}
    (v : Fin n → F) : v + v = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (v i)

theorem vec_add_self_eq_zero {m : ℕ} {K : Type} [Field K] [CharP K 2]
    (y : Fin m → K) : y + y = 0 := by
  rw [← two_smul K y, CharTwo.two_eq_zero, zero_smul]

section

open Matrix
variable {F : Type} [Field F] [CharP F 2]

theorem sq_eq_add_one {a : F} (h3 : a ^ 3 = 1) (h1 : a ≠ 1) : a ^ 2 = a + 1 := by
  have h : (a - 1) * (a ^ 2 + a + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) h1
  · linear_combination h - (a + 1) * (CharTwo.two_eq_zero : (2 : F) = 0)

end

section

open Matrix
variable {K : Type} [Field K]

theorem one_ne_of_sq_add [CharP K 2] {ω : K} (hω : ω ^ 2 + ω + 1 = 0) : (1 : K) ≠ ω := by
  intro h1
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [← h1] at hω
  have h10 : (1 : K) = 0 := by linear_combination hω - h2
  exact one_ne_zero h10

end

section

open Polynomial
variable {L : Type} [Field L]

theorem pow_two_pow_injective_of_charTwo [CharP L 2] (i : ℕ) :
    Function.Injective (fun x : L => x ^ 2 ^ i) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro x y h
  exact (iterateFrobenius L 2 i).injective (by simpa [iterateFrobenius_def] using h)

end

section

open scoped Matrix
variable {F : Type} [Field F] [Finite F] [CharP F 2]

omit [Finite F] in
theorem c2slomqns_neg_eq {ι : Type*} (v : ι → F) : -v = v := by
  ext a
  exact CharTwo.neg_eq (v a)

end

section

open scoped MatrixGroups
variable {F : Type} [Field F] [CharP F 2]

theorem ofNat_eq_mod_two (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : F) = ((n % 2 : ℕ) : F) := by
  rw [← Nat.cast_ofNat (R := F) (n := n), CharP.cast_eq_mod F 2]
  rfl

end

section

open scoped MatrixGroups
variable {F : Type} [Field F] {n : ℕ} [CharP F 2]

end

section

open scoped MatrixGroups
variable {p : ℕ} {K : Type*} [Field K]

theorem td_intCast_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p] (b : ℤ) :
    (b : K) ^ p = b := by
  have h := congrArg (ZMod.castHom (dvd_refl p) K) (ZMod.pow_card (b : ZMod p))
  rwa [map_pow, map_intCast] at h

end

section

open scoped commutatorElement
variable {K : Type*} [Field K] [CharP K 2]

end

section

open scoped commutatorElement
variable {K : Type} [Field K] [CharP K 2]

theorem neg_one_unit : (-1 : Kˣ) = 1 := Units.ext (by simp [CharTwo.neg_eq])

end

section

variable {FieldType : Type fieldUniverse} [Field FieldType]

theorem char_prime_power_eq_one
    (prime : ℕ) (prime_prime : prime.Prime) [CharP FieldType prime]
    (scalar : FieldType) (exponent : ℕ) (power_one : scalar ^ (prime ^ exponent) = 1) :
    scalar = 1 := by
  let : Fact prime.Prime := ⟨prime_prime⟩
  have difference_power : (scalar - 1) ^ (prime ^ exponent) = 0 := by
    rw [sub_pow_char_pow, power_one, one_pow, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero difference_power)

end

section

variable {K : Type} [Field K]

theorem ggNSPosPF3C_omega_ne_zero [CharP K 2] {ω : K} (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 := by
  intro h
  rw [h] at hω
  simp at hω

end

section

variable {K : Type} [Field K] [CharP K 2]

end

end

end CFSG

end

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.E8TenAux
variable {L : Type} [Field L] [CharP L 2]

public theorem omega_add_one_ne_zero {ω : L} (hω : ω ^ 2 + ω + 1 = 0) : ω + 1 ≠ 0 := by
  intro h
  have h2 := RankThree.GF2n.Smith81.seg_two (K := L)
  have : ω = -1 := by linear_combination h
  rw [this] at hω
  exact one_ne_zero (by linear_combination hω)

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.E8TenAux
