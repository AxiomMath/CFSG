module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Tactic.Simproc.Factors
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Tactic.NormNum.NatLog

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.Factorization.Defs`

Lemmas about notions from `Mathlib.Data.Nat.Factorization.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem bmFact_le_of_dvd {a n : ℕ} (hn : n ≠ 0) (h : a ∣ n) (p : ℕ) :
    a.factorization p ≤ n.factorization p :=
  (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn h) hn).mpr h p

theorem dvd_of_forall_ordProj_dvd {d n : ℕ} (hd : d ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → p ^ d.factorization p ∣ n) : d ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero _
  refine (Nat.factorization_prime_le_iff_dvd hd hn.ne').mp fun p hp => ?_
  by_cases hpd : p ∣ d
  · exact (hp.pow_dvd_iff_le_factorization hn.ne').mp (h p hp hpd)
  · simp [Nat.factorization_eq_zero_of_not_dvd hpd]

theorem fac720_three : (720 : ℕ).factorization 3 = 2 := by
  have : (720 : ℕ) = 2 ^ 4 * (3 ^ 2 * 5) := by norm_num
  rw [this, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply, add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization, Nat.prime_five.factorization]
  simp

theorem fac_168 : Nat.factorization 168 2 = 3 := by
  have h1 : 2 ^ 3 ∣ 168 := by norm_num
  have h2 : ¬ 2 ^ 4 ∣ 168 := by norm_num
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by norm_num)] at h1 h2
  omega

theorem fac_384 : (384 : ℕ).factorization 2 = 7 := by
  have h : (384 : ℕ) = 2 ^ 7 * 3 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]

theorem fac_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization 3 = a.factorization 3 + b.factorization 3 := by
  simp [Nat.factorization_mul ha hb]

theorem fac_range : (88704000 : ℕ).factorization 2 = 10 := by
  have h : (88704000 : ℕ) = 2 ^ 10 * 86625 := by norm_num
  have h2 : ¬ 2 ∣ 86625 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow,
    Nat.Prime.factorization Nat.prime_two]
  simp [Nat.factorization_eq_zero_of_not_dvd h2]

theorem fac_two_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).factorization 2 = x.factorization 2 + y.factorization 2 := by
  rw [Nat.factorization_mul hx hy]
  rfl

theorem fac_zero {n : ℕ} (h : ¬ 3 ∣ n) : n.factorization 3 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h

theorem fact_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (r : ℕ) :
    (a * b).factorization r = a.factorization r + b.factorization r := by
  rw [Nat.factorization_mul ha hb, add_apply]

theorem factorization_12096 : (12096 : ℕ).factorization 3 = 3 := by
  rw [show (12096 : ℕ) = 3 ^ 3 * 448 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num), add_zero]

theorem factorization_12_three : Nat.factorization 12 3 = 1 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  rw [h12, Nat.factorization_mul (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)]
  simp [Nat.prime_three]

theorem factorization_1440 : (1440 : ℕ).factorization 2 = 5 := by
  norm_num [Nat.factorization]

theorem factorization_168 : (168 : ℕ).factorization 3 = 1 := by
  rw [Nat.factorization_def _ Nat.prime_three, ← Nat.padicValNat_def]
  decide +kernel

theorem factorization_2160K : Nat.factorization 2160 2 = 4 := by
  decide +kernel

theorem factorization_25920 : (25920 : ℕ).factorization 2 = 6 := by
  rw [show (25920 : ℕ) = 2 ^ 6 * 405 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_336 : (336 : ℕ).factorization 2 = 4 := by
  have hprod : (336 : ℕ) = 2 ^ 4 * 21 := by norm_num
  rw [hprod, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.factorization_pow, smul_apply, Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 21)]
  rfl

theorem factorization_360 : Nat.factorization 360 2 = 3 := by
  decide +kernel

theorem factorization_3600 : (3600 : ℕ).factorization 2 = 4 := by
  have h : (3600 : ℕ) = 2 ^ 4 * 225 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_51840 : (51840 : ℕ).factorization 3 = 4 := by
  have h : (51840 : ℕ) = 3 ^ 4 * 640 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_5616_thirteen : Nat.factorization 5616 13 = 1 := by
  have h : (5616 : ℕ) = 13 ^ 1 * 432 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow (by norm_num), Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_58320 : (Nat.factorization 58320) 3 = 6 := by
  rw [show 58320 = 3 ^ 6 * 80 by norm_num, Nat.factorization_mul (by positivity) (by positivity),
    add_apply, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_604800 : (604800 : ℕ).factorization 2 = 7 := by
  rw [show (604800 : ℕ) = 2 ^ 7 * 4725 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  simp

theorem factorization_720 : Nat.factorization 720 2 = 4 := by
  decide +kernel

theorem factorization_95040 : (95040 : ℕ).factorization 3 = 3 := by
  rw [show (95040 : ℕ) = 3 ^ 3 * 3520 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_960 : (960 : ℕ).factorization 2 = 6 := by
  rw [show (960 : ℕ) = 2 ^ 6 * 15 by norm_num, Nat.factorization_mul (by positivity) (by norm_num),
    add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num), add_zero]

theorem factorization_D4_split {q p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : 2 ≤ q)
    (hpq : ¬ p ∣ q) (hd : p ∣ q ^ 2 - 1) :
    (q ^ 12 * (q ^ 2 - 1) * (q ^ 6 - 1) * (q ^ 8 + q ^ 4 + 1)).factorization p =
      (q ^ 3 * ((q ^ 3) ^ 2 - 1)).factorization p + (q * (q ^ 2 - 1)).factorization p := by
  have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hmod : q ^ 2 ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' h1).2 hd).symm
  have h4 : q ^ 4 ≡ 1 [MOD p] := by
    simpa [← pow_mul] using hmod.pow 2
  have h8 : q ^ 8 ≡ 1 [MOD p] := by
    simpa [← pow_mul] using hmod.pow 4
  have hmod8 : q ^ 8 + q ^ 4 + 1 ≡ 3 [MOD p] := (h8.add h4).add_right 1
  have hp3 : ¬ p ∣ q ^ 8 + q ^ 4 + 1 := by
    intro h
    have h3 : p ∣ 3 := Nat.modEq_zero_iff_dvd.1 ((Nat.modEq_zero_iff_dvd.2 h).symm.trans hmod8).symm
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have hq0 : ¬ p ∣ q ^ 8 := fun h => hpq (hp.dvd_of_dvd_pow h)
  have e : q ^ 12 * (q ^ 2 - 1) * (q ^ 6 - 1) * (q ^ 8 + q ^ 4 + 1) =
      (q ^ 3 * ((q ^ 3) ^ 2 - 1)) * (q * (q ^ 2 - 1)) * (q ^ 8 * (q ^ 8 + q ^ 4 + 1)) := by
    rw [show (q ^ 3) ^ 2 = q ^ 6 by ring]
    ring
  have hA : q ^ 3 * ((q ^ 3) ^ 2 - 1) ≠ 0 := by
    have : 1 < (q ^ 3) ^ 2 := Nat.one_lt_pow (by norm_num) (Nat.one_lt_pow (by norm_num) (by omega))
    have : 0 < (q ^ 3) ^ 2 - 1 := by omega
    positivity
  have hB : q * (q ^ 2 - 1) ≠ 0 := by
    have : 1 < q ^ 2 := Nat.one_lt_pow (by norm_num) (by omega)
    have : 0 < q ^ 2 - 1 := by omega
    positivity
  have hC : q ^ 8 * (q ^ 8 + q ^ 4 + 1) ≠ 0 := by positivity
  rw [e, Nat.factorization_mul (mul_ne_zero hA hB) hC, Nat.factorization_mul hA hB,
    add_apply, add_apply]
  have hz : (q ^ 8 * (q ^ 8 + q ^ 4 + 1)).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by
      rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · exact hq0 h
      · exact hp3 h)
  rw [hz, add_zero]

theorem factorization_E6_five : (51840 : ℕ).factorization 5 = 1 := by
  rw [show (51840 : ℕ) = 5 ^ 1 * 10368 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    add_apply, Nat.Prime.factorization_pow (by norm_num), Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_E6_two : (51840 : ℕ).factorization 2 = 7 := by
  rw [show (51840 : ℕ) = 2 ^ 7 * 405 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_card_three : (4245696 : ℕ).factorization 3 = 6 := by
  have h : (4245696 : ℕ) = 3 ^ 6 * 5824 := by norm_num
  rw [h, Nat.factorization_mul (by positivity) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three]
  simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 5824 by norm_num)]

theorem factorization_eq_of_card {q : ℕ} (C N : ℕ)
    (hC : ordProj[5] C = 5 * ordProj[5] ((q * q + 1) ^ 4)) (hN : N = (q * q + 1) ^ 4 * 5) :
    N.factorization 5 = C.factorization 5 := by
  have h0 : (q * q + 1) ^ 4 ≠ 0 := by positivity
  have h2 : ordProj[5] N = ordProj[5] ((q * q + 1) ^ 4) * 5 := by
    rw [hN, Nat.ordProj_mul 5 h0 (by norm_num)]
    have : ordProj[5] 5 = 5 := by
      simpa using Nat.ordProj_self_pow (p := 5) (k := 1) Nat.prime_five
    rw [this]
  have h3 : 5 ^ N.factorization 5 = 5 ^ C.factorization 5 := by
    show ordProj[5] N = ordProj[5] C
    rw [h2, hC, mul_comm]
  exact Nat.pow_right_injective (by norm_num) h3

theorem factorization_eq_of_dvd {p n k : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h1 : p ^ k ∣ n)
    (h2 : ¬ p ^ (k + 1) ∣ n) : n.factorization p = k := by
  have e1 := (hp.pow_dvd_iff_le_factorization hn).1 h1
  have e2 := mt (hp.pow_dvd_iff_le_factorization hn).2 h2
  omega

theorem factorization_eq_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h1 : p ∣ n) (h2 : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn h1
  by_contra hne
  exact h2 ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))

theorem factorization_eq_one_of {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h1 : p ∣ n)
    (h2 : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have a := (hp.pow_dvd_iff_le_factorization hn).1 (by rw [pow_one]; exact h1)
  have b : ¬ 2 ≤ n.factorization p := fun h => h2 ((hp.pow_dvd_iff_le_factorization hn).2 h)
  omega

theorem factorization_five_eq_one {n m : ℕ} (h : n = 5 * m) (hm : ¬ 5 ∣ m) :
    n.factorization 5 = 1 := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 5)
  rw [h, show 5 * m = 5 ^ 1 * m by ring, Nat.factorization_mul (by norm_num) hm0,
    add_apply, Nat.Prime.factorization_pow Nat.prime_five, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm]

theorem factorization_mul_self {p N : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    (p * N).factorization p = 1 := by
  rw [Nat.factorization_mul hp.ne_zero (by rintro rfl; simp at hpN), add_apply,
    hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hpN]

theorem factorization_pow_mul_of_not_dvd {p k m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hm0 : m ≠ 0) :
    (p ^ k * m).factorization p = k := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0, add_apply,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero, Nat.Prime.factorization_pow hp,
    Finsupp.single_eq_same]

theorem factorization_q_mul {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) :
    (p ^ f * ((p ^ f) ^ 2 - 1)).factorization p = f := by
  have hq1 : 1 < p ^ f := Nat.one_lt_pow (by omega) hp.one_lt
  have hq2 : 1 < (p ^ f) ^ 2 := Nat.one_lt_pow (by norm_num) hq1
  have hne : (p ^ f) ^ 2 - 1 ≠ 0 := by omega
  have hndvd : ¬ p ∣ (p ^ f) ^ 2 - 1 := by
    intro h
    have h1 : p ∣ (p ^ f) ^ 2 := dvd_pow (dvd_pow_self p (by omega)) (by norm_num)
    have h2 := Nat.dvd_sub h1 h
    rw [show (p ^ f) ^ 2 - ((p ^ f) ^ 2 - 1) = 1 by omega] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  rw [Nat.factorization_mul (pow_ne_zero f hp.ne_zero) hne, add_apply,
    Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

theorem factorization_seventytwo_three : (72 : ℕ).factorization 3 = 2 := by
  have h : (72 : ℕ) = 3 ^ 2 * 8 := by norm_num
  rw [h, Nat.factorization_mul (by positivity) (by norm_num), add_apply,
    Nat.factorization_pow_self (by norm_num : Nat.Prime 3),
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 8)]

theorem factorization_six_mul_eq {x : ℕ} (hx : x ≠ 0) :
    (6 * x).factorization 3 = (3 * x).factorization 3 := by
  rw [show 6 * x = 2 * (3 * x) by ring, Nat.factorization_mul (by norm_num) (by positivity),
    add_apply, Nat.factorization_eq_zero_of_not_dvd (by norm_num), zero_add]

theorem factorization_sixty : (60 : ℕ).factorization 2 = 2 := by
  have h : (60 : ℕ) = 2 ^ 2 * 15 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  simp

theorem factorization_sp48 : (3 ^ 4 * 13045760 : ℕ).factorization 3 = 4 := by
  rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num), add_zero]

theorem factorization_three : (460815505920 : ℕ).factorization 3 = 4 := by
  rw [show (460815505920 : ℕ) = 3 ^ 4 * 5689080320 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_three_120 : (120 : ℕ).factorization 3 = 1 := by
  rw [show (120 : ℕ) = 3 * 40 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    add_apply, Nat.prime_three.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_three_25920 : (25920 : ℕ).factorization 3 = 4 := by
  rw [show (25920 : ℕ) = 3 ^ 4 * 320 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num), add_zero]

theorem factorization_three_360 : (360 : ℕ).factorization 3 = 2 := by
  rw [show (360 : ℕ) = 3 ^ 2 * 40 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_three_576 : (576 : ℕ).factorization 3 = 2 := by
  rw [show (576 : ℕ) = 3 ^ 2 * 64 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    add_apply, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num), add_zero]

theorem factorization_three_604800 : (604800 : ℕ).factorization 3 = 3 := by
  rw [show (604800 : ℕ) = 3 ^ 3 * 22400 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  simp

theorem factorization_three_card : (443520 : ℕ).factorization 3 = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [Nat.factorization_def _ Nat.prime_three]
  have h : (443520 : ℕ) = 3 ^ 2 * 49280 := by norm_num
  rw [h, Nat.multiplicity_mul (by norm_num) (by norm_num), Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_three_card_UX : (3265920 : ℕ).factorization 3 = 6 := by
  have h : (3265920 : ℕ) = 3 ^ 6 * 4480 := by norm_num
  rw [h, Nat.factorization_mul (by positivity) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three]
  simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 4480 by norm_num)]

theorem factorization_three_mcl : (898128000 : ℕ).factorization 3 = 6 := by
  have h : (898128000 : ℕ) = 3 ^ 6 * 1232000 := by norm_num
  rw [h, Nat.factorization_mul (by positivity) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three]
  simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 1232000 by norm_num)]

theorem factorization_three_pow_mul (a b : ℕ) (hb : ¬ 3 ∣ b) : (3 ^ a * b).factorization 3 = a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero 3)
  rw [Nat.factorization_def _ Nat.prime_three, Nat.multiplicity_mul (pow_ne_zero a (by norm_num)) hb0,
      Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hb, add_zero]

theorem factorization_three_sixty : (60 : ℕ).factorization 3 = 1 := by
  have h60 : (60 : ℕ) = 3 ^ 1 * 20 := by norm_num
  rw [h60, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three]
  rw [Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  simp

theorem factorization_twentyFour : (24 : ℕ).factorization 2 = 3 := by
  have : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
  rw [this, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
  simp

theorem factorization_twenty_thousand_two : (20160 : ℕ).factorization 2 = 6 := by
  have h : (20160 : ℕ) = 2 ^ 6 * 315 := by norm_num
  rw [h, Nat.factorization_mul (by positivity) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 315)]
  simp

theorem factorization_two : (2 ^ 13 * 21 : ℕ).factorization 2 = 13 := by
  rw [Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num), add_zero]

theorem factorization_two_29120 : (29120 : ℕ).factorization 2 = 6 := by
  have h : (29120 : ℕ) = 2 ^ 6 * 455 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_two_card : (44352000 : ℕ).factorization 2 = 9 := by
  have h : (44352000 : ℕ) = 2 ^ 9 * 86625 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_two_eq {n k : ℕ} (hn : n ≠ 0) (h1 : 2 ^ k ∣ n) (h2 : ¬ 2 ^ (k + 1) ∣ n) :
    n.factorization 2 = k := by
  apply le_antisymm
  · by_contra hlt
    exact h2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).2 (by omega))
  · exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).1 h1

theorem factorization_two_le_of_dvd {A B : ℕ} (h : A ∣ B) (hB : B ≠ 0) :
    A.factorization 2 ≤ B.factorization 2 :=
  (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hB h) hB).2 h 2

theorem factorization_two_mul (k m : ℕ) (hm : Odd m) : (2 ^ k * m).factorization 2 = k := by
  have hm0 : m ≠ 0 := (Odd.pos hm).ne'
  rw [Nat.factorization_mul (by positivity) hm0, add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd
      (fun h => (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 h)),
    add_zero]

theorem factorization_two_mul_odd {a b : ℕ} (ha : a ≠ 0) (hb : Odd b) :
    (a * b).factorization 2 = a.factorization 2 := by
  rw [Nat.factorization_mul ha hb.pos.ne',
    add_apply, Nat.factorization_eq_zero_of_not_dvd (fun h =>
      (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr h)), add_zero]

theorem factorization_two_mul_of_odd_D4 {a b : ℕ} (ha : Odd a) (hb : b ≠ 0) :
    (a * b).factorization 2 = b.factorization 2 := by
  rw [Nat.factorization_mul (Nat.pos_of_ne_zero (by rintro rfl; exact (Nat.not_odd_zero ha))).ne'
    hb, add_apply, Nat.factorization_eq_zero_of_not_dvd ha.not_two_dvd_nat, zero_add]

theorem factorization_two_mul_sq_sub_one (q : ℕ) (h : q % 8 = 3 ∨ q % 8 = 5) :
    (q * (q ^ 2 - 1)).factorization 2 = 3 := by
  obtain ⟨m, hm, hq⟩ : ∃ m, Odd m ∧ q * (q ^ 2 - 1) = 8 * m := by
    rcases h with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, q = 8 * k + 3 := ⟨q / 8, by omega⟩
      have e : (8 * k + 3) ^ 2 - 1 = 8 * ((2 * k + 1) * (4 * k + 1)) := by
        have : (8 * k + 3) ^ 2 = 64 * k ^ 2 + 48 * k + 9 := by ring
        have h2 : 8 * ((2 * k + 1) * (4 * k + 1)) = 64 * k ^ 2 + 48 * k + 8 := by ring
        omega
      refine ⟨(8 * k + 3) * ((2 * k + 1) * (4 * k + 1)), ?_, ?_⟩
      · have o1 : Odd (8 * k + 3) := ⟨4 * k + 1, by ring⟩
        have o2 : Odd (2 * k + 1) := ⟨k, rfl⟩
        have o3 : Odd (4 * k + 1) := ⟨2 * k, by ring⟩
        exact o1.mul (o2.mul o3)
      · rw [e]; ring
    · obtain ⟨k, rfl⟩ : ∃ k, q = 8 * k + 5 := ⟨q / 8, by omega⟩
      have e : (8 * k + 5) ^ 2 - 1 = 8 * ((2 * k + 1) * (4 * k + 3)) := by
        have : (8 * k + 5) ^ 2 = 64 * k ^ 2 + 80 * k + 25 := by ring
        have h2 : 8 * ((2 * k + 1) * (4 * k + 3)) = 64 * k ^ 2 + 80 * k + 24 := by ring
        omega
      refine ⟨(8 * k + 5) * ((2 * k + 1) * (4 * k + 3)), ?_, ?_⟩
      · have o1 : Odd (8 * k + 5) := ⟨4 * k + 2, by ring⟩
        have o2 : Odd (2 * k + 1) := ⟨k, rfl⟩
        have o3 : Odd (4 * k + 3) := ⟨2 * k + 1, by ring⟩
        exact o1.mul (o2.mul o3)
      · rw [e]; ring
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [hq, Nat.factorization_mul (by norm_num) hm0]
  have h8 : (Nat.factorization 8) 2 = 3 := by
    have : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [this, Nat.Prime.factorization_pow Nat.prime_two]; simp
  have : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro hd; exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd))
  simp [this, h8]

theorem factorization_two_of_odd {n : ℕ} (h : Odd n) : n.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun hd => (Nat.not_even_iff_odd.2 h) (even_iff_two_dvd.2 hd)

theorem factorization_two_one_twenty : (120 : ℕ).factorization 2 = 3 := by
  rw [show (120 : ℕ) = 2 ^ 3 * 15 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    add_apply, Nat.prime_two.factorization_pow,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  simp

theorem factorization_two_pow_mul (k n : ℕ) (hn : ¬ 2 ∣ n) : (2 ^ k * n).factorization 2 = k := by
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero 2)
  rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hn0]
  simp [Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hn]

theorem factorization_two_pow_mul_odd {k m : ℕ} (hm : Odd m) : (2 ^ k * m).factorization 2 = k := by
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hm.pos.ne', add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]

theorem factorization_two_pow_mul_three (k : ℕ) :
    (2 ^ k * 3).factorization 2 = k := by
  rw [Nat.factorization_mul_apply_of_coprime
      ((by decide : Nat.Coprime 2 3).pow_left k),
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), Nat.add_zero]

theorem factorization_two_pred (q : ℕ) (h : q % 4 = 3) : (q - 1).factorization 2 = 1 := by
  have hm : q - 1 = 2 * ((q - 1) / 2) := by omega
  have hodd : ¬ 2 ∣ (q - 1) / 2 := by omega
  have hne : (q - 1) / 2 ≠ 0 := by omega
  rw [hm, Nat.factorization_mul (by norm_num) hne, add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hodd]

theorem factorization_two_succ (q : ℕ) (h : q % 4 = 1) : (q + 1).factorization 2 = 1 := by
  have hm : q + 1 = 2 * ((q + 1) / 2) := by omega
  have hodd : ¬ 2 ∣ (q + 1) / 2 := by omega
  have hne : (q + 1) / 2 ≠ 0 := by omega
  rw [hm, Nat.factorization_mul (by norm_num) hne, add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hodd]

theorem factorization_two_twelve : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow Nat.prime_two]
  simp [Nat.factorization_eq_zero_of_not_dvd]

theorem k32_factorization_two {n k i : ℕ} (h : n = 2 ^ k * i) (hi : i % 2 = 1) :
    n.factorization 2 = k := by
  have hi0 : i ≠ 0 := by omega
  rw [h, Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hi0]
  simp [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ i),
    Nat.Prime.factorization_pow Nat.prime_two]

theorem k32_two_pow_factorization {N k i : ℕ} (h : N = 2 ^ k * i) (hi : Odd i) :
    2 ^ N.factorization 2 = 2 ^ k := by
  have hi0 : i ≠ 0 := hi.pos.ne'
  have hnd : ¬ 2 ∣ i := by
    have := Nat.odd_iff.mp hi
    omega
  rw [h, Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hi0]
  simp [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.Prime.factorization_pow Nat.prime_two]

theorem mod8_of_two_val {q : ℕ} (hodd : Odd q) (h : (q ^ 2 - 1).factorization 2 = 3) :
    q % 8 = 3 ∨ q % 8 = 5 := by
  have hne : q ^ 2 - 1 ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have hp : Nat.Prime 2 := Nat.prime_two
  have h8 : 2 ^ 3 ∣ q ^ 2 - 1 := (hp.pow_dvd_iff_le_factorization hne).2 (by omega)
  have h16 : ¬ 2 ^ 4 ∣ q ^ 2 - 1 := fun hd => by
    have := (hp.pow_dvd_iff_le_factorization hne).1 hd
    omega
  have hq1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by rcases hodd with ⟨k, rfl⟩; omega)
  have hmod : (q ^ 2) % 16 = ((q % 16) ^ 2) % 16 := Nat.pow_mod q 2 16
  have hr : q % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have hodd' : q % 2 = 1 := Nat.odd_iff.1 hodd
  norm_num at h8 h16
  generalize hr' : q % 16 = r at hmod hr
  have hq8 : q % 8 = r % 8 := by omega
  rw [hq8]
  interval_cases r <;> omega

theorem ordProj_eq_one {s n : ℕ} (h : ¬ s ∣ n) : s ^ n.factorization s = 1 := by
  rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero]

theorem ordProj_two_eq_two {n : ℕ} (h : n % 4 = 2) : ordProj[2] n = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (2 * k + 1) := ⟨n / 4, by omega⟩
  rw [Nat.factorization_mul (by norm_num) (by omega), add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by omega), pow_one]

theorem ordProj_two_le_of_dvd {m k : ℕ} (hk : k ≠ 0) (h : m ∣ k) : ordProj[2] m ≤ ordProj[2] k :=
  Nat.le_of_dvd (Nat.ordProj_pos _ _) (Nat.ordProj_dvd_ordProj_of_dvd hk h 2)

theorem ordProj_two_mul_odd {a m : ℕ} (ha : a ≠ 0) (hm : Odd m) :
    ordProj[2] (a * m) = ordProj[2] a := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  rw [Nat.factorization_mul ha hm0, add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => (Nat.not_even_iff_odd.mpr hm)
      (even_iff_two_dvd.mpr h)), add_zero]

theorem ordProj_two_of_odd {n : ℕ} (hn : Odd n) : ordProj[2] n = 1 := by
  rw [Nat.factorization_eq_zero_of_not_dvd hn.not_two_dvd_nat, pow_zero]

theorem ordProj_two_pow (a : ℕ) : ordProj[2] (2 ^ a) = 2 ^ a := by
  rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]

theorem ordProj_two_pow_mul_odd {k m : ℕ} (hm : Odd m) : ordProj[2] (2 ^ k * m) = 2 ^ k := by
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (Nat.pos_of_ne_zero
      (fun h => by simp [h] at hm)).ne', add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (Nat.not_even_iff_odd.2 hm ∘ even_iff_two_dvd.2),
    add_zero]

theorem two_factorization_card_P1408 : (177408000 : ℕ).factorization 2 = 11 := by
  rw [show (177408000 : ℕ) = 2 ^ 11 * 86625 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem two_factorization_eq_one_of_mod_four (m : ℕ) (h : m % 4 = 2) : m.factorization 2 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  have hk0 : k ≠ 0 := by omega
  have h1 : (2 * k).factorization 2 = 1 + k.factorization 2 := by
    rw [Nat.factorization_mul (by norm_num) hk0]
    simp [Nat.Prime.factorization_self Nat.prime_two]
  have h2 : k.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  rw [hk, h1, h2]

theorem two_le_ordProj_two {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n) : 2 ≤ ordProj[2] n := by
  have h := (Nat.prime_two.pow_dvd_iff_dvd_ordProj (k := 1) hn).1 (by rwa [pow_one])
  rw [pow_one] at h
  exact Nat.le_of_dvd (Nat.ordProj_pos n 2) h

theorem two_pow_mul_odd_factorization {m : ℕ} (hm : Odd m) (n : ℕ) :
    (2 ^ n * m).factorization 2 = n := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [Nat.factorization_mul (by positivity) hm0]
  simp [Nat.Prime.factorization_pow Nat.prime_two]
  exact Nat.factorization_eq_zero_of_not_dvd (by
    rintro ⟨c, hc⟩; obtain ⟨k, hk⟩ := hm; omega)

theorem two_val_pow_mul_odd (f : ℕ) {m : ℕ} (hm : Odd m) :
    (2 ^ f * m).factorization 2 = f := by
  rw [Nat.factorization_mul (by positivity) hm.pos.ne', add_apply,
    Nat.factorization_pow, smul_apply, Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat, smul_eq_mul, mul_one, add_zero]

theorem uni_factorization_su38 : (5515776 : ℕ).factorization 2 = 9 := by
  rw [show (5515776 : ℕ) = 2 ^ 9 * 10773 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num), add_zero]

section

theorem K332_factorization_three_card_psu_three_three : (6048 : ℕ).factorization 3 = 3 := by
  have h : (6048:ℕ) = 3^3 * 224 := by norm_num
  rw [h, Nat.factorization_mul (a := 3^3) (b := 224) (by norm_num) (by norm_num),
    add_apply, Nat.factorization_eq_zero_of_not_dvd (p := 3) (n := 224) (by norm_num),
    add_zero]
  rw [Nat.Prime.factorization_pow (p := 3) (k := 3) Nat.prime_three]
  simp

theorem K332_factorization_three_g2_sq {q : ℕ} (hq : 2 ≤ q) (h1 : 3 ∣ q + 1) :
    ((q ^ 2) ^ 6 * ((q ^ 2) ^ 6 - 1) * ((q ^ 2) ^ 2 - 1)).factorization 3 =
      (q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1)).factorization 3 := by
  have hnq : ¬ 3 ∣ q := by omega
  have hq6 : q ^ 6 = (q ^ 2) ^ 3 := by rw [← pow_mul]
  rw [hq6]
  generalize hx : q ^ 2 = x
  have hx4 : 4 ≤ x := by rw [← hx]; nlinarith
  have hnx : ¬ 3 ∣ x := fun h => hnq (Nat.prime_three.dvd_of_dvd_pow (hx ▸ h))
  have hx1 : 3 ∣ x - 1 := by
    rw [← hx, show q ^ 2 - 1 = (q + 1) * (q - 1) by rw [← Nat.sq_sub_sq, one_pow]]
    exact h1.mul_right _
  have lte : ∀ m : ℕ, m ≠ 0 → multiplicity 3 (x ^ m - 1) =
      multiplicity 3 (x - 1) + multiplicity 3 m := fun m hm => by
    have := Nat.multiplicity_pow_sub_pow (p := 3) (by decide) (by omega : 1 < x) hx1 hnx hm
    rwa [one_pow] at this
  have key : ∀ k : ℕ, k ≠ 0 → ∀ y : ℕ, y ≠ 0 →
      (x ^ k * (x ^ k - 1) * y).factorization 3 = multiplicity 3 (x ^ k - 1) + multiplicity 3 y := by
    intro k hk y hy
    have hpos : x ^ k - 1 ≠ 0 := by
      have : 1 < x ^ k := Nat.one_lt_pow hk (by omega)
      omega
    have hxk : x ^ k ≠ 0 := pow_ne_zero _ (by omega)
    rw [Nat.factorization_def _ Nat.prime_three, Nat.multiplicity_mul (mul_ne_zero hxk hpos) hy,
      Nat.multiplicity_mul hxk hpos, multiplicity_eq_zero_of_not_dvd
        (fun h => hnx (Nat.prime_three.dvd_of_dvd_pow h)), zero_add]
  have hx2 : x ^ 2 - 1 ≠ 0 := by
    have : 1 < x ^ 2 := Nat.one_lt_pow two_ne_zero (by omega)
    omega
  have hx0 : x - 1 ≠ 0 := by omega
  have v2 : multiplicity 3 2 = 0 := multiplicity_eq_zero_of_not_dvd (by norm_num)
  have v3 : multiplicity 3 3 = 1 := Nat.Prime.multiplicity_self
  have v6 : multiplicity 3 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by norm_num, Nat.multiplicity_mul (by norm_num) (by norm_num), v3, v2]
  rw [key 6 (by norm_num) _ hx2, key 3 (by norm_num) _ hx0, lte 6 (by norm_num),
    lte 3 (by norm_num), lte 2 (by norm_num), v6, v3, v2]
  omega

theorem eq_pow_mul_pow_of_prime_dvd {n p q : ℕ} (hn : n ≠ 0) (hpq : p ≠ q)
    (h : ∀ r : ℕ, r.Prime → r ∣ n → r = p ∨ r = q) :
    n = p ^ n.factorization p * q ^ n.factorization q := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod_of_support_subset _ (s := {p, q}) ?_ _ (fun _ _ => pow_zero _),
    Finset.prod_pair hpq]
  intro r hr
  rw [Nat.support_factorization] at hr
  have := h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  simpa using this

theorem fac_two_six : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 ^ 1 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num),
    add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  simp

theorem fact_1512 : Nat.factorization 1512 3 = 3 := by
  rw [show (1512 : ℕ) = 3 ^ 3 * 56 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
  rw [add_apply, Nat.Prime.factorization_pow Nat.prime_three]
  rw [Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  simp

theorem factorization_144 : (144 : ℕ).factorization 3 = 2 := by
  rw [show (144 : ℕ) = 3 ^ 2 * 16 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num), add_zero]

theorem factorization_20160_three : (20160 : ℕ).factorization 3 = 2 := by
  have h : (20160 : ℕ) = 3 ^ 2 * 2240 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_24 : Nat.factorization 24 3 = 1 := by
  have h : (24 : ℕ) = 3 * 8 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_self Nat.prime_three,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_241920 : (241920 : ℕ).factorization 2 = 8 := by
  rw [show (241920 : ℕ) = 2 ^ 8 * 945 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  simp

theorem factorization_2_three : (2 : ℕ).factorization 3 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization_3_three : (3 : ℕ).factorization 3 = 1 :=
  Nat.Prime.factorization_self Nat.prime_three

theorem factorization_504_three : (504 : ℕ).factorization 3 = 2 := by
  rw [show (504 : ℕ) = 3 ^ 2 * 56 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    add_apply, Nat.Prime.factorization_pow (by norm_num), Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_6_three : (6:ℕ).factorization 3 = 1 := by
  rw [show (6:ℕ) = 3 * 2 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    add_apply, Nat.Prime.factorization_self Nat.prime_three,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ (3:ℕ) ∣ 2), add_zero]

lemma factorization_7920_eleven : (7920 : ℕ).factorization 11 = 1 := by
  have h : (7920 : ℕ) = 11 * 720 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_self Nat.prime_eleven,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_card_P1408_eleven : (177408000 : ℕ).factorization 11 = 1 := by
  rw [show (177408000 : ℕ) = 11 * 16128000 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_self Nat.prime_eleven,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_eight_mul_odd {u : ℕ} (hu : Odd u) : (8 * u).factorization 2 = 3 := by
  rw [Nat.factorization_mul (by norm_num) (by rintro rfl; simp at hu), add_apply,
    show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (by
      rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hu)]

theorem factorization_eq_of_decomp {q a b n : ℕ} (hq : q.Prime) (hn : n = q ^ a * b) (hb : ¬ q ∣ b) :
    n.factorization q = a := by
  subst hn
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (dvd_zero q)
  rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hb0, add_apply,
    hq.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hb,
    add_zero]

theorem factorization_eq_of_pow_dvd_not {N p k : ℕ} (hp : p.Prime) (hN : N ≠ 0)
    (hk1 : p ^ k ∣ N) (hk2 : ¬ p ^ (k + 1) ∣ N) : N.factorization p = k := by
  have low : k ≤ N.factorization p := (hp.pow_dvd_iff_le_factorization hN).mp hk1
  have high : ¬ k + 1 ≤ N.factorization p := fun h =>
    hk2 ((hp.pow_dvd_iff_le_factorization hN).mpr h)
  omega

theorem factorization_prime_pow_mul {p : ℕ} (hp : p.Prime) (k m : ℕ) (hm : ¬ p ∣ m) (hm0 : m ≠ 0) :
    (p ^ k * m).factorization p = k := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0, add_apply,
    Nat.Prime.factorization_pow hp]
  simp [Nat.factorization_eq_zero_of_not_dvd hm]

theorem factorization_seventyTwo_two : (72 : ℕ).factorization 2 = 3 := by
  rw [show (72 : ℕ) = 2 ^ 3 * 9 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 9)]
  simp

theorem factorization_three_eq_one_of_dvd
    {n : ℕ} (hn : n ≠ 0) (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n) :
    n.factorization 3 = 1 := by
  have h1 : 1 ≤ n.factorization 3 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hn).1 (by simpa using h3)
  have h2 : ¬ 2 ≤ n.factorization 3 := fun h =>
    h9 (by simpa using (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hn).2 h)
  omega

lemma factorization_three_gcd_eq_zero {m q : ℕ} (hm : ¬ 3 ∣ m) :
    (Nat.gcd m q).factorization 3 = 0 := by
  refine Nat.factorization_eq_zero_of_not_dvd ?_
  intro h
  exact hm (Nat.dvd_gcd_iff.mp h).1

theorem factorization_three_j3 : (50232960 : ℕ).factorization 3 = 5 := by
  rw [show (50232960 : ℕ) = 3 ^ 5 * 206720 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_three_pow_of_not_dvd {q k : ℕ} (h3 : ¬ 3 ∣ q) : (q ^ k).factorization 3 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun hd => h3 (Nat.prime_three.dvd_of_dvd_pow hd)

theorem factorization_two_2520 :
    (2520 : ℕ).factorization 2 = 3 := by
  rw [show 2520 = 2 ^ 3 * 315 by norm_num]
  rw [Nat.factorization_mul (by norm_num) (by norm_num)]
  rw [Nat.factorization_pow]
  simp [Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 315)]

theorem factorization_two_576 : (576 : ℕ).factorization 2 = 6 := by
  rw [show (576 : ℕ) = 2 ^ 6 * 9 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

theorem factorization_two_card_pgsp45 : (9360000 : ℕ).factorization 2 = 7 := by
  have h : (9360000 : ℕ) = 2 ^ 7 * 73125 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  simp

theorem factorization_two_eq_six {m : ℕ} (hm : Odd m) : (1344 * m).factorization 2 = 6 := by
  have hm0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm
  have h21 : ¬ 2 ∣ 21 * m := (Odd.mul (by decide) hm).not_two_dvd_nat
  rw [show 1344 * m = 2 ^ 6 * (21 * m) by ring,
    Nat.factorization_mul (by norm_num) (by positivity), add_apply,
    Nat.factorization_eq_zero_of_not_dvd h21, Nat.factorization_pow,
    smul_apply, Nat.prime_two.factorization_self]
  rfl

theorem factorization_two_factorial_eight : (Nat.factorial 8).factorization 2 = 7 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.factorization_def _ Nat.prime_two, multiplicity_factorial (b := 5) (by norm_num)]
  decide

theorem factorization_two_of_eq_two_pow_mul_odd {k m : ℕ} (hm0 : m ≠ 0) (hm : ¬ 2 ∣ m) :
    Nat.factorization (2 ^ k * m) 2 = k := by
  rw [Nat.factorization_mul (pow_ne_zero k (by norm_num)) hm0]
  change (Nat.factorization (2 ^ k) + Nat.factorization m) 2 = k
  rw [add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

theorem l210A_factorization_two_pow_mul_odd (a b : ℕ) (hb : b % 2 = 1) :
    (2 ^ a * b).factorization 2 = a := by
  have hb0 : b ≠ 0 := by omega
  rw [Nat.factorization_mul (pow_ne_zero a (by norm_num)) hb0, add_apply,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by omega)]
  simp

theorem l2cr_ofg_fact3_three_mul (m : ℕ) (hm : m ≠ 0) :
    (3 * m).factorization 3 = 1 + m.factorization 3 := by
  rw [Nat.factorization_mul (by norm_num) hm, add_apply,
    Nat.Prime.factorization_self Nat.prime_three]

theorem ltromm_factorization_504 : (504 : ℕ).factorization 2 = 3 := by
  rw [show (504 : ℕ) = 2 ^ 3 * 63 by norm_num]
  rw [Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.factorization_pow_self (p := 2) (n := 3) (by norm_num : Nat.Prime 2),
    Nat.factorization_eq_zero_of_not_dvd (p := 2) (n := 63) (by norm_num : ¬ 2 ∣ 63), add_zero]

theorem ordBM_factorization_M_seven :
    (808017424794512875886459904961710757005754368000000000 : ℕ).factorization 7 = 6 := by
  rw [show (808017424794512875886459904961710757005754368000000000 : ℕ) =
      7 ^ 6 * 6868034788179354485685895374900855570432000000000 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow (by norm_num), Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

lemma ordProj_list_prod (p : ℕ) (L : List ℕ) (hL : ∀ x ∈ L, x ≠ 0) :
    p ^ (L.prod).factorization p = (L.map fun x => p ^ x.factorization p).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
      have ha : a ≠ 0 := hL a (by simp)
      have ht : ∀ x ∈ t, x ≠ 0 := fun x hx => hL x (by simp [hx])
      have htprod : t.prod ≠ 0 := List.prod_ne_zero fun h0 => ht 0 h0 rfl
      rw [List.prod_cons, List.map_cons, List.prod_cons,
        Nat.ordProj_mul p ha htprod, ih ht]

theorem ordProj_two_prod {ι : Type*} (J : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ J, f i ≠ 0) :
    2 ^ (∏ i ∈ J, f i).factorization 2 = ∏ i ∈ J, 2 ^ (f i).factorization 2 := by
  rw [Nat.factorization_prod hf, sum_apply, Finset.prod_pow_eq_pow_sum]

theorem qsExcS_factorization_titsOrder_le (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (17971200 : ℕ).factorization p ≤ 3 := by
  by_contra h
  push Not at h
  have h4 : p ^ 4 ∣ 17971200 := (hp.pow_dvd_iff_le_factorization (by norm_num)).2 h
  have hle : p ^ 4 ≤ 17971200 := Nat.le_of_dvd (by norm_num) h4
  have hp65 : p ≤ 65 := by
    by_contra hc
    push Not at hc
    have : 66 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hc 4
    omega
  interval_cases p <;> norm_num at h4

theorem s1611e3_eq_two_pow_mul_three_pow (n : ℕ) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3) :
    n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
  have h32 : (Nat.factorization 3) 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have h23 : (Nat.factorization 2) 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  apply Nat.eq_of_factorization_eq hn (by positivity)
  intro p
  by_cases hp : p.Prime
  · by_cases h2 : p = 2
    · subst h2
      simp [Nat.factorization_mul, Nat.factorization_pow, Nat.prime_two.factorization, h32]
    · by_cases h3 : p = 3
      · subst h3
        simp [Nat.factorization_mul, Nat.factorization_pow, Nat.prime_three.factorization, h23]
      · have hnd : ¬ p ∣ n := fun hd => by
          rcases h p hp hd with rfl | rfl
          · exact h2 rfl
          · exact h3 rfl
        have h0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
        rw [h0]
        have h2' : (Nat.factorization 2) p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd
            (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
        have h3' : (Nat.factorization 3) p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd
            (fun hd => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd))
        simp [Nat.factorization_mul, Nat.factorization_pow, h2', h3']
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem s16t3_eq_of_dvd_two_pow_mul_three_pow {n x a : ℕ}
    (hn : n ∣ 2 ^ x * 3 ^ a) :
    n = 2 ^ (n.factorization 2) * 3 ^ (n.factorization 3) := by
  have hpos : 0 < 2 ^ x * 3 ^ a := by positivity
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hpos.ne' (zero_dvd_iff.mp hn)
  have hsupp : n.factorization.support ⊆ {2, 3} := by
    intro q hq
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
    obtain ⟨hqprime, hqdvd, -⟩ := hq
    rcases (Nat.Prime.dvd_mul hqprime).1 (hqdvd.trans hn) with h | h
    · exact Finset.mem_insert.2 (Or.inl ((Nat.prime_dvd_prime_iff_eq hqprime
        Nat.prime_two).1 (hqprime.dvd_of_dvd_pow h)))
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2
        ((Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_three).1 (hqprime.dvd_of_dvd_pow h))))
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  rw [Finsupp.prod_of_support_subset _ hsupp _ fun _ _ => pow_zero _,
    Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]

theorem s16t3_eq_two_pow_mul_three_pow {n : ℕ} (hn : n ≠ 0)
    (h : ∀ r : ℕ, r.Prime → r ∣ n → r = 2 ∨ r = 3) :
    n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
  have hsub : n.factorization.support ⊆ {2, 3} := by
    intro r hr
    rw [Nat.support_factorization] at hr
    have := h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
    simpa using this
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod_of_support_subset _ hsub _ (by simp), Finset.prod_pair (by norm_num)]

theorem szj_not_two_dvd {p r k : ℕ} (hp2' : Nat.Coprime 2 p) (hr : r ≠ 0)
    (hd : 2 ^ (r.factorization 2) * 2 ∣ r * p ^ k) : False := by
  have hcop : Nat.Coprime (2 ^ (r.factorization 2 + 1)) (p ^ k) :=
    Nat.Coprime.pow _ _ hp2'
  have hpow : 2 ^ (r.factorization 2 + 1) ∣ r * p ^ k := by
    rw [pow_succ (2 : ℕ) (r.factorization 2)]
    exact hd
  have h3 : 2 ^ (r.factorization 2 + 1) ∣ r := Nat.Coprime.dvd_of_dvd_mul_right hcop hpow
  exact Nat.pow_succ_factorization_not_dvd hr Nat.prime_two h3

theorem two_pow_factorization_14400 : 2 ^ (14400 : ℕ).factorization 2 = 64 := by
  rw [Nat.factorization_def 14400 Nat.prime_two]
  have h1 : (14400 : ℕ) = 2 ^ 6 * 225 := by norm_num
  rw [h1, Nat.multiplicity_mul (by norm_num) (by norm_num), Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ (2 : ℕ) ∣ 225)]
  norm_num

end

end CFSG
