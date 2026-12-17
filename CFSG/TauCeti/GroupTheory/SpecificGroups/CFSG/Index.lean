module

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Tactic.NormNum.Prime
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Index
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `TauCeti.GroupTheory.SpecificGroups.CFSG.Index`

Lemmas about notions from `TauCeti.GroupTheory.SpecificGroups.CFSG.Index` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open TauCeti in
theorem F4_valid (q : PrimePower) : (TauCeti.LieTypeIndex.F4 q).Valid := by
  simp

theorem card_ge_two (q : TauCeti.PrimePower) : 2 ≤ q.card := by
  rw [TauCeti.PrimePower.card_def]
  exact le_trans q.prime_p.two_le (Nat.le_self_pow q.exponent_pos.ne' q.p)

theorem card_two_pow {q : TauCeti.PrimePower} (hp : q.p = 2) : q.card = 2 ^ q.exponent := by
  rw [TauCeti.PrimePower.card_def, hp]

theorem lieSOrd_p_eq {q' : TauCeti.PrimePower} {r k : ℕ} (hr : r.Prime) (h : q'.card = r ^ k) :
    q'.p = r := by
  have h1 : q'.p ∣ r ^ k := by
    rw [← h, TauCeti.PrimePower.card_def]
    exact dvd_pow_self q'.p q'.exponent_pos.ne'
  exact (Nat.prime_dvd_prime_iff_eq q'.prime_p hr).1 (q'.prime_p.dvd_of_dvd_pow h1)

theorem odd_exponent_of_not_dvd {Q : TauCeti.PrimePower} (hQ : Q.p = 2) (h : ¬ 3 ∣ Q.card - 1) :
    Odd Q.exponent := by
  by_contra hne
  rw [Nat.not_odd_iff_even] at hne
  obtain ⟨k, hk⟩ := hne
  apply h
  rw [TauCeti.PrimePower.card_def, hQ, hk, ← two_mul, pow_mul]
  have := Nat.sub_one_dvd_pow_sub_one (2 ^ 2) k
  simpa using this

theorem one_le_primePower_card_excFive (q : TauCeti.PrimePower) : 1 ≤ q.card := by
  rw [TauCeti.PrimePower.card_def]
  exact Nat.one_le_pow _ _ q.prime_p.pos

theorem p_eq_three_of_card {q : TauCeti.PrimePower} (hq : q.card = 3) : q.p = 3 := by
  rw [TauCeti.PrimePower.card_def] at hq
  exact ((Nat.Prime.pow_eq_iff Nat.prime_three).1 hq).1

theorem p_eq_two_of_card_eq_two {q : TauCeti.PrimePower} (h : q.card = 2) : q.p = 2 := by
  have h2 : q.p ^ q.exponent = 2 := by rw [← TauCeti.PrimePower.card_def]; exact h
  exact ((Nat.Prime.pow_eq_iff Nat.prime_two).1 h2).1

theorem primePower_card_four {q : TauCeti.PrimePower} (h : q.card = 4) :
    q.p = 2 ∧ q.exponent = 2 := by
  have h4 : q.p ^ q.exponent = 4 := by rw [← TauCeti.PrimePower.card_def]; exact h
  have hd : q.p ∣ 2 ^ 2 := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, ← h4]
    exact dvd_pow_self _ (Nat.pos_iff_ne_zero.1 q.exponent_pos)
  have hp2 : q.p = 2 :=
    (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 (q.prime_p.dvd_of_dvd_pow hd)
  refine ⟨hp2, ?_⟩
  rw [hp2] at h4
  exact Nat.pow_right_injective (le_refl 2) (by simpa using h4)

theorem primePower_card_seven {q : TauCeti.PrimePower} (hq : q.card = 7) :
    q.p = 7 ∧ q.exponent = 1 := by
  have hdvd : q.p ∣ 7 := by
    rw [← hq, TauCeti.PrimePower.card_def]
    exact dvd_pow_self q.p (Nat.ne_of_gt q.exponent_pos)
  have h7 : q.p = 7 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hdvd with h | h
    · exact absurd h q.prime_p.ne_one
    · exact h
  have hpow : q.p ^ q.exponent = 7 := by
    rw [← TauCeti.PrimePower.card_def]
    exact hq
  rw [h7] at hpow
  exact ⟨h7, ((by norm_num : Nat.Prime 7).pow_eq_iff.mp hpow).2⟩

theorem primePower_eight (q : TauCeti.PrimePower) (h : q.card = 8) : q.p = 2 ∧ q.exponent = 3 := by
  have hdvd : q.p ∣ q.card := by
    rw [TauCeti.PrimePower.card_def]
    exact dvd_pow_self q.p q.exponent_pos.ne'
  rw [h] at hdvd
  have h2 : q.p ∣ 2 := q.prime_p.dvd_of_dvd_pow (n := 3) (by norm_num; exact hdvd)
  have hp : q.p = 2 := (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 h2
  refine ⟨hp, ?_⟩
  have h8 : q.p ^ q.exponent = 8 := (TauCeti.PrimePower.card_def q).symm.trans h
  rw [hp, show (8 : ℕ) = 2 ^ 3 by norm_num] at h8
  exact Nat.pow_right_injective le_rfl h8

theorem primePower_eq_of_card {q : TauCeti.PrimePower} {r : ℕ} (hr : r.Prime) (h : q.card = r) :
    q.p = r ∧ q.exponent = 1 :=
  (Nat.Prime.pow_eq_iff hr).1 ((TauCeti.PrimePower.card_def q).symm.trans h)

theorem primePower_eq_three {q : TauCeti.PrimePower} (h : q.card = 3) :
    q.p = 3 ∧ q.exponent = 1 :=
  (Nat.Prime.pow_eq_iff Nat.prime_three).mp (by rw [← TauCeti.PrimePower.card_def]; exact h)

theorem primePower_eq_two_three {q : TauCeti.PrimePower} (h : q.card = 8) : q.p = 2 ∧ q.exponent = 3 := by
  have h' : q.p ^ q.exponent = 2 ^ 3 := by rw [← TauCeti.PrimePower.card_def, h]; norm_num
  obtain ⟨m, hm⟩ : ∃ m, q.exponent = m + 1 := ⟨q.exponent - 1, by have := q.exponent_pos; omega⟩
  rw [hm] at h'
  obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj q.prime_p Nat.prime_two h'
  exact ⟨h1, by omega⟩

theorem primePower_p_eq_two_of_card {q : TauCeti.PrimePower} {n : ℕ} (hn : n = 2 ∨ n = 4)
    (hq : q.card = n) : q.p = 2 := by
  have h1 : q.card = q.p ^ q.exponent := TauCeti.PrimePower.card_def q
  have hp : q.p.Prime := q.prime_p
  have h2 : q.p ∣ n := by
    rw [← hq, h1]
    exact dvd_pow_self _ (by have := q.exponent_pos; omega)
  rcases hn with rfl | rfl
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2
  · have h4 : q.p ∣ 2 ^ 2 := by simpa using h2
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h4)

theorem primePower_two (q : TauCeti.PrimePower) (h : q.card = 2) :
    q.p = 2 ∧ q.exponent = 1 := by
  have h1 : q.p ^ q.exponent = 2 := by rw [← TauCeti.PrimePower.card_def]; exact h
  have hp : q.p ∣ 2 := h1 ▸ dvd_pow_self _ q.exponent_pos.ne'
  have hp2 : q.p = 2 := (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 hp
  refine ⟨hp2, ?_⟩
  rw [hp2] at h1
  exact Nat.pow_right_injective (le_refl 2) (by simpa using h1)

theorem seven_le_card_of_valid_A_one {q : TauCeti.PrimePower}
    (hv : (TauCeti.LieTypeIndex.A 1 q).Valid) : 7 ≤ q.card := by
  rw [TauCeti.LieTypeIndex.valid_iff, TauCeti.LieTypeIndex.inStandardRange_iff,
    TauCeti.LieTypeIndex.isDuplicateRepresentative_iff] at hv
  obtain ⟨⟨-, h4⟩, hdup⟩ := hv
  have h4' := h4 rfl
  have hne : q.card ≠ 4 ∧ q.card ≠ 5 := by
    constructor <;> intro h <;> exact hdup (Or.inl ⟨rfl, by omega⟩)
  have hne6 : q.card ≠ 6 := by
    intro h6
    rw [TauCeti.PrimePower.card_def] at h6
    have hl : q.p ≤ 6 := h6 ▸ Nat.le_self_pow q.exponent_pos.ne' _
    have he : q.exponent ≤ 2 := by
      by_contra hlt
      have : 2 ^ 3 ≤ q.p ^ q.exponent :=
        (Nat.pow_le_pow_left q.prime_p.two_le 3).trans (Nat.pow_le_pow_right q.prime_p.pos (by omega))
      omega
    have hpr := q.prime_p
    have hep := q.exponent_pos
    generalize q.p = a at *
    generalize q.exponent = b at *
    interval_cases a <;> interval_cases b <;>
      first | (norm_num at h6; done) | exact absurd hpr (by norm_num)
  omega

open TauCeti in
theorem three_le_card_of_valid_twistedA_two {q : PrimePower}
    (hv : (LieTypeIndex.twistedA 2 q).Valid) : 3 ≤ q.card :=
  ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1).2 rfl

section

theorem card_mod_three_of_even {q : TauCeti.PrimePower} (h2 : q.p = 2) (he : Even q.exponent) :
    q.card % 3 = 1 := by
  obtain ⟨k, hk⟩ := he
  rw [TauCeti.PrimePower.card_def, h2, hk, ← two_mul, pow_mul]
  norm_num [Nat.pow_mod]

theorem card_mod_three_of_odd {q : TauCeti.PrimePower} (h2 : q.p = 2) (ho : Odd q.exponent) :
    q.card % 3 = 2 := by
  obtain ⟨k, hk⟩ := ho
  rw [TauCeti.PrimePower.card_def, h2, hk, pow_succ, pow_mul]
  norm_num [Nat.mul_mod, Nat.pow_mod]

theorem card_ne_two {q : TauCeti.PrimePower} (h : q.p ≠ 2) : q.card ≠ 2 := by
  intro hc
  apply h
  have hd : q.p ∣ 2 := by
    rw [← hc, TauCeti.PrimePower.card_def]
    exact dvd_pow_self _ q.exponent_pos.ne'
  exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 hd

theorem caseU_prime_eq_two_of_card_eight (q : TauCeti.PrimePower) (h : q.card = 8) : q.p = 2 := by
  have hdvd : q.p ∣ q.card := by
    rw [TauCeti.PrimePower.card_def]
    exact dvd_pow_self q.p q.exponent_pos.ne'
  rw [h] at hdvd
  have h2 : q.p ∣ 2 := q.prime_p.dvd_of_dvd_pow (n := 3) (by norm_num; exact hdvd)
  exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 h2

theorem four_le_of_valid_D {r : ℕ} {q : TauCeti.PrimePower}
    (hv : (TauCeti.LieTypeIndex.D r q).Valid) : 4 ≤ r :=
  (TauCeti.LieTypeIndex.inStandardRange_iff _).mp ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1

theorem four_le_of_valid_twistedD {r : ℕ} {q : TauCeti.PrimePower}
    (hv : (TauCeti.LieTypeIndex.twistedD r q).Valid) : 4 ≤ r :=
  (TauCeti.LieTypeIndex.inStandardRange_iff _).mp ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1

theorem i2tHold_pp_eq {q q' : TauCeti.PrimePower} (hq : q.p = 2) (h : q'.card = q.card) :
    q'.p = 2 ∧ q'.exponent = q.exponent := by
  have hcardq : q'.p ^ q'.exponent = 2 ^ q.exponent := by
    rw [← TauCeti.PrimePower.card_def, h, TauCeti.PrimePower.card_def, hq]
  have hp2 : q'.p = 2 := by
    have hdvd : q'.p ∣ 2 ^ q.exponent := by
      rw [← hcardq]
      exact dvd_pow_self _ (Nat.pos_iff_ne_zero.1 q'.exponent_pos)
    exact (Nat.prime_dvd_prime_iff_eq q'.prime_p Nat.prime_two).1 (q'.prime_p.dvd_of_dvd_pow hdvd)
  refine ⟨hp2, ?_⟩
  have h2 := hcardq
  rw [hp2] at h2
  exact Nat.pow_right_injective (le_refl 2) h2

theorem pe_of_card_prime {r : ℕ} (hr : r.Prime) (q : TauCeti.PrimePower) (h : q.card = r) :
    q.p = r ∧ q.exponent = 1 := by
  have hc : q.p ^ q.exponent = r := (TauCeti.PrimePower.card_def q).symm.trans h
  have hdvd : q.p ∣ r := by
    rw [← hc]
    exact dvd_pow_self _ q.exponent_pos.ne'
  have hpr : q.p = r := (Nat.prime_dvd_prime_iff_eq q.prime_p hr).1 hdvd
  rw [hpr] at hc
  have h1 : r ^ q.exponent = r ^ 1 := by rw [hc, pow_one]
  exact ⟨hpr, Nat.pow_right_injective hr.two_le h1⟩

theorem primePower_eq_of_card_pow {q : TauCeti.PrimePower} {r s : ℕ} (hr : r.Prime) (hs : 0 < s)
    (h : q.card = r ^ s) : q.p = r ∧ q.exponent = s := by
  rw [TauCeti.PrimePower.card_def] at h
  obtain ⟨m, hm⟩ : ∃ m, q.exponent = m + 1 := ⟨q.exponent - 1, by have := q.exponent_pos; omega⟩
  obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [hm, hk] at h
  obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj q.prime_p hr h
  exact ⟨h1, by omega⟩

theorem primePower_p_eq_two_of_card_four {q : TauCeti.PrimePower} (hq : q.card = 4) :
    q.p = 2 := by
  have hpd : q.p ∣ 2 ^ 2 := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, ← hq, TauCeti.PrimePower.card_def]
    exact dvd_pow_self _ q.exponent_pos.ne'
  exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 (q.prime_p.dvd_of_dvd_pow hpd)

theorem primePower_two_of_card_eq {q : TauCeti.PrimePower} {k : ℕ} (h : q.card = 2 ^ k) :
    q.p = 2 ∧ q.exponent = k := by
  have h' : q.p ^ q.exponent = 2 ^ k := q.card_def.symm.trans h
  have hp2 : q.p = 2 := by
    have hdvd : q.p ∣ 2 ^ k := by
      rw [← h']
      exact dvd_pow_self q.p q.exponent_pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 (q.prime_p.dvd_of_dvd_pow hdvd)
  have hexp : q.exponent = k := by
    rw [hp2] at h'
    exact Nat.pow_right_injective (a := 2) (by norm_num) h'
  exact ⟨hp2, hexp⟩

theorem reeF4_valid {b : ℕ} (hb : 1 ≤ b) : (TauCeti.LieTypeIndex.reeF4 b).Valid := by
  refine (TauCeti.LieTypeIndex.valid_iff _).2 ⟨?_, ?_⟩
  · simpa [TauCeti.LieTypeIndex.inStandardRange_iff] using hb
  · simp [TauCeti.LieTypeIndex.isDuplicateRepresentative_iff]

theorem t2021Layer_p_eq_two_of_card_eq_eight {q : TauCeti.PrimePower} (h : q.card = 8) :
    q.p = 2 := by
  rw [TauCeti.PrimePower.card_def] at h
  have h1 : q.p ∣ 2 ^ 3 := by
    rw [show (2 : ℕ) ^ 3 = 8 by norm_num, ← h]
    exact dvd_pow_self q.p (Nat.pos_iff_ne_zero.mp q.exponent_pos)
  exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 (q.prime_p.dvd_of_dvd_pow h1)

theorem valid_A_one_two_pow (n : ℕ) (hn : Odd n) (hn1 : 1 < n) (hpos : 0 < n) :
    (TauCeti.LieTypeIndex.A 1 ⟨2, n, Nat.prime_two, hpos⟩).Valid := by
  obtain ⟨k, hk⟩ := hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [TauCeti.LieTypeIndex.valid_iff, TauCeti.LieTypeIndex.inStandardRange_iff,
    TauCeti.LieTypeIndex.isDuplicateRepresentative_iff, TauCeti.PrimePower.card_def]
  have h8 : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

theorem valid_A_two_of_ne_two {q : TauCeti.PrimePower} (h2 : q.card ≠ 2) :
    (TauCeti.LieTypeIndex.A 2 q).Valid := by
  rw [TauCeti.LieTypeIndex.valid_iff, TauCeti.LieTypeIndex.inStandardRange_iff,
    TauCeti.LieTypeIndex.isDuplicateRepresentative_iff]
  refine ⟨⟨by norm_num, fun h => absurd h (by norm_num)⟩, ?_⟩
  rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
  · exact absurd h (by norm_num)
  · exact h2 h
  · exact absurd h (by norm_num)

open TauCeti in
theorem valid_B_two {Q : PrimePower} (h2 : Q.card ≠ 2) (h3 : Q.card ≠ 3) :
    (LieTypeIndex.B 2 Q).Valid := by
  rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
    LieTypeIndex.isDuplicateRepresentative_iff]
  simp only [true_and, le_refl]
  exact ⟨h2, h3⟩

theorem yk2_p_ne_two_of_card_mod_two {q : TauCeti.PrimePower} (h : q.card % 2 = 1) :
    q.p ≠ 2 := by
  intro h2
  have hd : 2 ∣ q.card := by
    rw [TauCeti.PrimePower.card_def, h2]
    exact dvd_pow_self 2 (Nat.pos_iff_ne_zero.1 q.exponent_pos)
  omega

end

end CFSG
