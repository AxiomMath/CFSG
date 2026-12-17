module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Prime
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Bool
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Int.Pow
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Range
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.UInt.Basic
public import Init.Data.UInt.BasicAux
public import Init.Data.UInt.Bitwise
public import Init.Data.UInt.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Nat.Defs`

Lemmas about notions from `Mathlib.Algebra.Group.Nat.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem S_lt {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    a ^ 3 * ((a ^ 2 - 1) * (a ^ 3 - 1)) < b ^ 3 * ((b ^ 2 - 1) * (b ^ 3 - 1)) := by
  have h1 : a ^ 3 < b ^ 3 := Nat.pow_lt_pow_left hab (by norm_num)
  have h2 : a ^ 2 - 1 ≤ b ^ 2 - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_left hab.le 2) 1
  have h3 : a ^ 3 - 1 ≤ b ^ 3 - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_left hab.le 3) 1
  have h4 : 4 ≤ a ^ 2 := by nlinarith
  have h5 : 8 ≤ a ^ 3 := by nlinarith
  have hpos : 0 < a ^ 2 - 1 := by omega
  have hpos' : 0 < a ^ 3 - 1 := by omega
  have h6 : (a ^ 2 - 1) * (a ^ 3 - 1) ≤ (b ^ 2 - 1) * (b ^ 3 - 1) := Nat.mul_le_mul h2 h3
  calc a ^ 3 * ((a ^ 2 - 1) * (a ^ 3 - 1)) < b ^ 3 * ((a ^ 2 - 1) * (a ^ 3 - 1)) :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hpos hpos')
    _ ≤ b ^ 3 * ((b ^ 2 - 1) * (b ^ 3 - 1)) := Nat.mul_le_mul_left _ h6

theorem add_dvd_cube_add (q : ℕ) : q + 1 ∣ q ^ 3 + 1 :=
  ⟨q ^ 2 - q + 1, by
    have : q ≤ q ^ 2 := by nlinarith
    zify [this]
    ring⟩

theorem add_eq_xor_of_disj : ∀ (n a b : ℕ), a < 2 ^ n → b < 2 ^ n →
    (∀ q, a.testBit q = true → b.testBit q = false) → a + b = a ^^^ b
  | 0, a, b, ha, hb, _ => by
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars
    rfl
  | n + 1, a, b, ha, hb, hd => by
    have ea : a = 2 ^ 1 * (a / 2) + a % 2 := by omega
    have eb : b = 2 ^ 1 * (b / 2) + b % 2 := by omega
    have hd2 : ∀ q, (a / 2).testBit q = true → (b / 2).testBit q = false := by
      intro q hq
      rw [← Nat.testBit_succ] at hq ⊢
      exact hd _ hq
    have ih := add_eq_xor_of_disj n (a / 2) (b / 2) (by rw [Nat.pow_succ] at ha; omega)
      (by rw [Nat.pow_succ] at hb; omega) hd2
    have h0 : a % 2 + b % 2 = a % 2 ^^^ b % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> rw [h1, h2]
      · rfl
      · rfl
      · rfl
      · exfalso
        have := hd 0 (by rw [Nat.testBit_zero, h1]; rfl)
        rw [Nat.testBit_zero, h2] at this
        exact absurd this (by decide)
    have hlt : a % 2 ^^^ b % 2 < 2 ^ 1 :=
      Nat.xor_lt_two_pow (by omega) (by omega)
    have e : a + b = 2 ^ 1 * (a / 2 ^^^ b / 2) + (a % 2 ^^^ b % 2) := by
      rw [← ih, ← h0]
      omega
    rw [e]
    apply Nat.eq_of_testBit_eq
    intro q
    have ha' : a.testBit q = if q < 1 then (a % 2).testBit q else (a / 2).testBit (q - 1) := by
      conv_lhs => rw [ea]
      exact Nat.testBit_two_pow_mul_add _ (by omega) q
    have hb' : b.testBit q = if q < 1 then (b % 2).testBit q else (b / 2).testBit (q - 1) := by
      conv_lhs => rw [eb]
      exact Nat.testBit_two_pow_mul_add _ (by omega) q
    rw [Nat.testBit_two_pow_mul_add _ hlt, Nat.testBit_xor a b, ha', hb']
    split <;> simp only [Nat.testBit_xor]

theorem add_two_le_two_pow {b : ℕ} (hb : 2 ≤ b) : b + 2 ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem bit_lt {m S p : ℕ} (hm : m < 2 ^ S) (h : m.testBit p = true) : p < S := by
  by_contra hc
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact absurd h (by decide)

theorem byte_div256 (s i : ℕ) : s / 256 / 256 ^ i % 256 = s / 256 ^ (i + 1) % 256 := by
  rw [Nat.div_div_eq_div_mul, pow_succ']

theorem card_eq_64 {k m : ℕ} (h : 2 ^ k * m = 20160) (hm : ¬ 2 ∣ m) : 2 ^ k = 64 := by
  have hk : k < 15 := by
    by_contra hk
    have : 2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    nlinarith
  interval_cases k <;> omega

theorem card_psl_lt {n m : ℕ} (h : n < m) : 2 ^ n * (4 ^ n - 1) < 2 ^ m * (4 ^ m - 1) := by
  have ha : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) h
  have hc : 4 ^ n < 4 ^ m := Nat.pow_lt_pow_right (by norm_num) h
  have hd : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
  exact Nat.mul_lt_mul'' ha (by omega)

theorem card_sl3_cases {n : ℕ} (hn : 1 ≤ n) :
    (2 ^ n) ^ 3 * ((2 ^ n) ^ 2 - 1) * ((2 ^ n) ^ 3 - 1) = 168 ∨
      60480 ≤ (2 ^ n) ^ 3 * ((2 ^ n) ^ 2 - 1) * ((2 ^ n) ^ 3 - 1) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · left
    have : n = 1 := by omega
    subst this
    norm_num
  · right
    have hq : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
    have h1 : 4 ^ 3 ≤ (2 ^ n) ^ 3 := Nat.pow_le_pow_left hq 3
    have h2 : 4 ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hq 2
    calc 60480 = 4 ^ 3 * (4 ^ 2 - 1) * (4 ^ 3 - 1) := by norm_num
      _ ≤ (2 ^ n) ^ 3 * ((2 ^ n) ^ 2 - 1) * ((2 ^ n) ^ 3 - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.sub_le_sub_right h2 1))
          (Nat.sub_le_sub_right h1 1)

theorem cartan_three_power {n b : ℕ} (hn : 2 ≤ n)
    (h : 2 ^ n - 1 = 3 ^ b) : n = 2 := by
  by_contra hne
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h8 : 2 ^ (k + 3) = 2 ^ k * 8 := by rw [pow_add]; norm_num
  have hb : ∀ c : ℕ, 3 ^ c % 8 = 1 ∨ 3 ^ c % 8 = 3 := by
    intro c
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ]; omega
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rcases hb b with h1 | h1 <;> omega

theorem cctOr_eq (K j : Nat) : Nat.lor K (Nat.shiftLeft 1 j) = K ||| 2 ^ j := by
  rw [Nat.shiftLeft_eq', Nat.one_shiftLeft]
  rfl

theorem checkSL_a7 : ∀ q < 14, 2 ≤ q → q ^ 3 ∣ 2520 →
    2520 * Nat.gcd 3 (q - 1) ≠ q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 - 1)) := by
  decide

theorem checkSL_m24 : ∀ q < 626, 2 ≤ q → q ^ 3 ∣ 244823040 →
    244823040 * Nat.gcd 3 (q - 1) ≠ q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 - 1)) := by
  decide +kernel

theorem checkSU_a7 : ∀ q < 14, 2 ≤ q → q ^ 3 ∣ 2520 →
    2520 * Nat.gcd 3 (q + 1) ≠ q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 + 1)) := by
  decide

theorem checkSU_a8 : ∀ q < 28, 2 ≤ q → q ^ 3 ∣ 20160 →
    20160 * Nat.gcd 3 (q + 1) ≠ q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 + 1)) := by
  decide +kernel

theorem checkSU_m24 : ∀ q < 626, 2 ≤ q → q ^ 3 ∣ 244823040 →
    244823040 * Nat.gcd 3 (q + 1) ≠ q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 + 1)) := by
  decide +kernel

theorem cof_triality_le {q : ℕ} (hq : 2 ≤ q) : q ^ 8 + q ^ 4 + 1 ≤ q ^ 9 := by
  have h4 : 2 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
  have h8 : q ^ 8 = q ^ 4 * q ^ 4 := by ring
  have h9 : q ^ 9 = q ^ 8 * q := by ring
  nlinarith

theorem cofactor_lt {q : ℕ} (hq : 2 ≤ q) : (q ^ 2 - 1) * (q ^ 4 - 1) < (q ^ 4) ^ 2 - 1 := by
  have h4 : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ (by omega)
  have e : (q ^ 4) ^ 2 - 1 = (q ^ 4 + 1) * (q ^ 4 - 1) := by
    zify [h4, Nat.one_le_pow 2 (q ^ 4) (by omega)]
    ring
  rw [e]
  have h24 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h16 : 2 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

theorem coprime_four_pow_two_add_one {n : ℕ} (hn : 1 ≤ n) : Nat.Coprime 4 (2 ^ n + 1) := by
  have hodd : Odd (2 ^ n + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ⟨2 ^ m, by rw [pow_succ]; ring⟩
  rw [show 4 = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num : 0 < 2)]
  exact Nat.coprime_two_left.mpr hodd

theorem coprime_two_pow (a : ℕ) : (2 ^ (2 * a + 1) - 1).Coprime (2 ^ a + 1) := by
  obtain ⟨y, hy⟩ : ∃ y, 2 ^ a = y + 1 := ⟨2 ^ a - 1, by have := Nat.one_le_two_pow (n := a); omega⟩
  have h1 : 2 ^ (2 * a + 1) - 1 = 1 + (2 * y) * (2 ^ a + 1) := by
    rw [pow_succ, pow_mul', hy]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [h1, Nat.coprime_add_mul_right_left]
  exact Nat.coprime_one_left _

theorem coprime_two_pow_sub_one_add_one {m : ℕ} (hm : m ≠ 0) :
    Nat.Coprime (2 ^ m - 1) (2 ^ m + 1) := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hodd : Odd (2 ^ m - 1) :=
    Nat.Even.sub_odd h1 ((Nat.even_pow).mpr ⟨even_two, hm⟩) odd_one
  have he : 2 ^ m + 1 = (2 ^ m - 1) + 2 := by omega
  rw [he, Nat.coprime_self_add_right]
  exact Nat.coprime_two_right.mpr hodd

theorem cube_add_one (q : ℕ) (hq : 1 ≤ q) : q ^ 3 + 1 = (q + 1) * (q ^ 2 - q + 1) := by
  have h : q ≤ q ^ 2 := by nlinarith
  zify [h]
  ring

theorem cube_add_one_eq (p : ℕ) : p ^ 3 + 1 = (p + 1) * (p ^ 2 - p + 1) := by
  have h : p ≤ p ^ 2 := by nlinarith
  zify [h]; ring

theorem cube_sub_one (q : ℕ) (hq : 1 ≤ q) : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact Nat.sub_eq_of_eq_add (by ring)

theorem cube_sub_one_eq {q : ℕ} (hq : 1 ≤ q) : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
  have h3 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ hq
  zify [hq, h3]
  ring

theorem decomp_bit {c n : Nat} (hc : c < 2 ^ (n + 1)) :
    c = c % 2 ^ n ^^^ (if c.testBit n then 2 ^ n else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · split_ifs <;> simp [hi, show n ≠ i by omega]
  · by_cases hin : i = n
    · subst hin
      split_ifs with h <;> simp [h]
    · have : c.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
      split_ifs <;> simp [hi, this, Ne.symm hin]

theorem dvd_Z_t {ℓ t : ℕ} (h : ℓ ∣ t) (hc : ℓ ∣ t ^ 2 + 3 * t + 3) : ℓ ∣ 3 := by
  have e : t ^ 2 + 3 * t + 3 = t * (t + 3) + 3 := by ring
  rw [e] at hc
  exact (Nat.dvd_add_right (Dvd.dvd.mul_right h _)).1 hc

theorem dvd_cube_sub_one {q p : ℕ} (hq : 1 ≤ q) (h : p ∣ q ^ 2 + q + 1) : p ∣ q ^ 3 - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have h1 : (m + 1) ^ 3 = m * ((m + 1) ^ 2 + (m + 1) + 1) + 1 := by ring
  have h2 : (m + 1) ^ 3 - 1 = m * ((m + 1) ^ 2 + (m + 1) + 1) := by omega
  rw [h2]
  exact Dvd.dvd.mul_left h m

theorem dvd_of_card_dvd {a b : ℕ} (ha : 1 ≤ a)
    (h : 2 ^ a * ((2 ^ a) ^ 2 - 1) ∣ 2 ^ b * ((2 ^ b) ^ 2 - 1)) : a ∣ b := by
  have h2a : (2 ^ a) ^ 2 - 1 = 2 ^ (2 * a) - 1 := by rw [← pow_mul, mul_comm]
  have h2b : (2 ^ b) ^ 2 - 1 = 2 ^ (2 * b) - 1 := by rw [← pow_mul, mul_comm]
  have hodd : Nat.Coprime (2 ^ (2 * a) - 1) (2 ^ b) := by
    apply Nat.Coprime.pow_right
    refine Nat.coprime_two_right.mpr (Nat.Even.sub_odd Nat.one_le_two_pow ?_ odd_one)
    exact Nat.even_pow.mpr ⟨even_two, by omega⟩
  have hdvd : 2 ^ (2 * a) - 1 ∣ 2 ^ (2 * b) - 1 := by
    rw [h2a, h2b] at h
    exact hodd.dvd_of_dvd_mul_left ((Dvd.intro_left _ rfl).trans h)
  have hmod := Nat.pow_sub_one_mod_pow_sub_one 2 (2 * a) (2 * b)
  rw [Nat.mod_eq_zero_of_dvd hdvd] at hmod
  have hle : 2 ^ (2 * b % (2 * a)) ≤ 1 := by omega
  have hz : 2 * b % (2 * a) = 0 := by
    by_contra hne
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.pos_of_ne_zero hne)
    omega
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) (Nat.dvd_of_mod_eq_zero hz)

theorem dvd_of_ppd_dvd_pow_sub_one {p k j ℓ : ℕ} (hk : 0 < k) (hℓ : ℓ ∣ p ^ k - 1)
    (hprim : ∀ i : ℕ, 0 < i → i < k → ¬ ℓ ∣ p ^ i - 1) (hj : ℓ ∣ p ^ j - 1) : k ∣ j := by
  have hg : ℓ ∣ p ^ (Nat.gcd k j) - 1 := by
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd hℓ hj
  by_contra hkj
  have hgk : Nat.gcd k j < k :=
    lt_of_le_of_ne (Nat.gcd_le_left _ hk) (fun h => hkj (h ▸ Nat.gcd_dvd_right k j))
  exact hprim _ (Nat.gcd_pos_of_pos_left _ hk) hgk hg

theorem dvd_of_two_pow_sub_one_dvd {r k : ℕ} (_hr : 0 < r) (h : 2 ^ r - 1 ∣ 2 ^ k - 1) : r ∣ k := by
  have hg := Nat.pow_sub_one_gcd_pow_sub_one 2 r k
  rw [Nat.gcd_eq_left h] at hg
  have hp1 : 0 < 2 ^ r := pow_pos (by norm_num) r
  have hp2 : 0 < 2 ^ Nat.gcd r k := pow_pos (by norm_num) _
  have h2 : 2 ^ r = 2 ^ Nat.gcd r k := by omega
  have hr' : r = Nat.gcd r k := Nat.pow_right_injective (le_refl 2) h2
  have hd := Nat.gcd_dvd_right r k
  rw [← hr'] at hd
  exact hd

theorem dvd_one_of_SL_vw {ℓ t : ℕ} (h : ℓ ∣ t + 2) (hc : ℓ ∣ t ^ 2 + 3 * t + 3) : ℓ ∣ 1 := by
  have e : t ^ 2 + 3 * t + 3 = (t + 2) * (t + 1) + 1 := by ring
  rw [e] at hc
  exact (Nat.dvd_add_right (Dvd.dvd.mul_right h _)).1 hc

theorem dvd_sq_of_dvd_sub {p n : ℕ} (h : p ∣ 2 ^ n - 1) : p ∣ (2 ^ n) ^ 2 - 1 := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow _ _ h1
  have h3 : (2 ^ n) ^ 2 - 1 = (2 ^ n - 1) * (2 ^ n + 1) := by
    zify [h1, h2]
    ring
  rw [h3]
  exact h.mul_right _

theorem dvd_sq_sub_one_of_dvd {p Q : ℕ} (h : p ∣ Q - 1) : p ∣ Q ^ 2 - 1 :=
  h.trans (Nat.sub_one_dvd_pow_sub_one Q 2)

theorem dvd_two_pow_double_sub_one {q m : ℕ} (h : q ∣ 2 ^ m + 1) :
    q ∣ 2 ^ (2 * m) - 1 := by
  have h1 : 2 ^ (2 * m) - 1 = (2 ^ m + 1) * (2 ^ m - 1) := by
    rw [← Nat.sq_sub_sq, one_pow, ← pow_mul, mul_comm m 2]
  rw [h1]
  exact dvd_mul_of_dvd_left h _

theorem dvd_two_pow_sub_one_iff_mod {p : ℕ} (m : ℕ) : p ∣ 2 ^ m - 1 ↔ 1 % p = 2 ^ m % p :=
  (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).symm

theorem dvd_two_pow_two_mul {p f : ℕ} (h : p ∣ 2 ^ f - 1) : p ∣ 2 ^ (2 * f) - 1 := by
  refine h.trans ?_
  have := Nat.sub_dvd_pow_sub_pow (2 ^ f) 1 2
  rwa [one_pow, ← pow_mul, mul_comm] at this

theorem eight_dvd_card_psl_two {q : ℕ} (hq : q % 8 = 1 ∨ q % 8 = 7) :
    8 ∣ q * ((q ^ 2 - 1) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
  have e : ((2 * m + 1) ^ 2 - 1) / 2 = 2 * (m * (m + 1)) := by
    have : (2 * m + 1) ^ 2 - 1 = 2 * (2 * (m * (m + 1))) := by
      have h : (2 * m + 1) ^ 2 = 2 * (2 * (m * (m + 1))) + 1 := by ring
      omega
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [e]
  have h4 : 4 ∣ m * (m + 1) := by
    rcases hq with h | h
    · exact Dvd.dvd.mul_right (by omega : 4 ∣ m) _
    · exact Dvd.dvd.mul_left (by omega : 4 ∣ m + 1) _
  exact Dvd.dvd.mul_left (by obtain ⟨c, hc⟩ := h4; exact ⟨c, by rw [hc]; ring⟩) _

theorem eight_mul_le_four_pow {s : ℕ} (hs : 2 ≤ s) : 8 * s ≤ 4 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    rw [pow_succ]
    omega

theorem enc_cnt {cnt M : Nat} (h : cnt < 2 ^ 20) : Nat.land (cnt + 2 ^ 20 * M) 1048575 = cnt := by
  change (cnt + 2 ^ 20 * M) &&& (2 ^ 20 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem eq_five_of_mul {Q : ℕ} (h : Q * (Q ^ 2 - 1) = 120) : Q = 5 := by
  have hle : Q ≤ 5 := by
    by_contra h6
    have h6' : 6 ≤ Q := by omega
    have := Nat.mul_le_mul h6' (Nat.sub_le_sub_right (Nat.pow_le_pow_left h6' 2) 1)
    norm_num at this
    omega
  interval_cases Q <;> first | rfl | (norm_num at h)

theorem eq_of_bytes : ∀ (n : ℕ) {M M' : ℕ}, M < 256 ^ n → M' < 256 ^ n →
    (∀ k < n, M / 256 ^ k % 256 = M' / 256 ^ k % 256) → M = M'
  | 0, M, M', hM, hM', _ => by simp at hM hM'; omega
  | n + 1, M, M', hM, hM', h => by
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have ih := eq_of_bytes n (M := M / 256) (M' := M' / 256)
      (by rw [pow_succ'] at hM; omega) (by rw [pow_succ'] at hM'; omega) fun k hk => by
        have := h (k + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.mod_add_div M 256, ← Nat.mod_add_div M' 256, h0, ih]

theorem eq_of_mul_sq_sub_one_div_two_eq {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : x * (x ^ 2 - 1) / 2 = y * (y ^ 2 - 1) / 2) : x = y := by
  have key : ∀ a b : ℕ, 1 ≤ a → a < b → a * (a ^ 2 - 1) + 6 ≤ b * (b ^ 2 - 1) := by
    intro a b ha hab
    obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
    have h1 : (n + 1) ^ 2 - 1 = n * (n + 2) := by
      have : (n + 1) ^ 2 = n * (n + 2) + 1 := by ring
      omega
    have h2 : (n + 2) ^ 2 - 1 = (n + 1) * (n + 3) := by
      have : (n + 2) ^ 2 = (n + 1) * (n + 3) + 1 := by ring
      omega
    have hmono : (n + 2) * ((n + 2) ^ 2 - 1) ≤ b * (b ^ 2 - 1) := by
      apply Nat.mul_le_mul (by omega)
      apply Nat.sub_le_sub_right
      exact Nat.pow_le_pow_left (by omega) 2
    rw [h1]
    rw [h2] at hmono
    nlinarith
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have := key x y hx hxy
    omega
  · exact hxy
  · have := key y x hy hxy
    omega

theorem eq_of_mul_sq_sub_one_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a * (a ^ 2 - 1) = b * (b ^ 2 - 1)) : a = b := by
  have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ ha
  have hb2 : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ hb
  zify [ha2, hb2] at h
  have h0 : ((a : ℤ) - b) * ((a : ℤ) ^ 2 + a * b + b ^ 2 - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h0 with h1 | h1
  · omega
  · exfalso
    have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
    nlinarith

theorem eq_of_psl_card {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a * (a ^ 2 - 1) / 2 = b * (b ^ 2 - 1) / 2) : a = b := by
  have key : ∀ x y : ℕ, 2 ≤ x → x < y → x * (x ^ 2 - 1) / 2 < y * (y ^ 2 - 1) / 2 := by
    intro x y hx hxy
    have h1 : x * (x ^ 2 - 1) + 2 ≤ y * (y ^ 2 - 1) := by
      have hx2 : 1 ≤ x ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hy2 : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hxz : (2 : ℤ) ≤ x := by exact_mod_cast hx
      have hyz : (x : ℤ) + 1 ≤ y := by exact_mod_cast hxy
      zify [hx2, hy2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr hxz),
        mul_pos (by linarith : (0 : ℤ) < y) (by linarith : (0 : ℤ) < x)]
    calc x * (x ^ 2 - 1) / 2 < (x * (x ^ 2 - 1) + 2) / 2 := by omega
      _ ≤ y * (y ^ 2 - 1) / 2 := Nat.div_le_div_right h1
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (key a b ha hab).ne
  · exact hab
  · exact absurd h.symm (key b a hb hab).ne

theorem eq_of_testBit_lt {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ k < n, a.testBit k = b.testBit k) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact h k hk
  · have hle : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hle)]

theorem eq_of_two_pow_mul_four_pow_sub_one_eq {n m : ℕ} (h : 2 ^ n * (4 ^ n - 1) = 2 ^ m * (4 ^ m - 1)) :
    n = m := by
  have key : ∀ {n m : ℕ}, n < m → 2 ^ n * (4 ^ n - 1) < 2 ^ m * (4 ^ m - 1) := by
    intro n m hnm
    have h1 : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hnm
    have h2 : 4 ^ n < 4 ^ m := Nat.pow_lt_pow_right (by norm_num) hnm
    have h3 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h4 : 4 ^ n - 1 < 4 ^ m - 1 := by omega
    exact Nat.mul_lt_mul'' h1 h4
  rcases lt_trichotomy n m with hnm | hnm | hnm
  · exact absurd h (key hnm).ne
  · exact hnm
  · exact absurd h (key hnm).ne'

theorem eq_one_of_pow_three_of_pow_two_pow627 {M : Type*} [Monoid M] {w : M} (h3 : w ^ 3 = 1) {k : ℕ}
    (hk : w ^ 2 ^ k = 1) : w = 1 := by
  have h1 := orderOf_dvd_of_pow_eq_one h3
  have h2 := orderOf_dvd_of_pow_eq_one hk
  exact orderOf_eq_one_iff.1 (Nat.Coprime.eq_one_of_dvd
    (Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.pow_right k (by norm_num))) h2)

theorem eq_one_of_pow_two_pow_of_pow_three' {H : Type*} [Monoid H] {x : H} {k : ℕ}
    (h1 : x ^ 2 ^ k = 1) (h3 : x ^ 3 = 1) : x = 1 := by
  have hd1 := orderOf_dvd_of_pow_eq_one h1
  have hd3 := orderOf_dvd_of_pow_eq_one h3
  have hcop : Nat.Coprime (2 ^ k) 3 := Nat.Coprime.pow_left k (by norm_num)
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd3))

theorem even_case_f_sixteen (f idx : ℕ) (hf : 2 ≤ f) (hidx : idx % 2 = 1)
    (h : 2 ^ f * ((2 ^ f) ^ 2 - 1) = 16 * idx) : f = 4 := by
  by_cases hf5 : 5 ≤ f
  · exfalso
    have h32 : 2 ^ 5 ∣ 2 ^ f := Nat.pow_dvd_pow 2 hf5
    have : 32 ∣ 16 * idx := by
      rw [← h]
      exact Dvd.dvd.mul_right (by simpa using h32) _
    omega
  · have hf4 : f ≤ 4 := by omega
    interval_cases f
    · norm_num at h
      omega
    · norm_num at h
      omega
    · rfl

theorem exists_eq_two_pow_mul_three_pow {n i j : ℕ} (h : n ∣ 2 ^ i * 3 ^ j) :
    ∃ a b : ℕ, n = 2 ^ a * 3 ^ b := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp h
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hz
  exact ⟨a, b, rfl⟩

theorem exists_eq_two_pow_of_dvd {m n : ℕ} (h : m ∣ 2 ^ n) : ∃ k : ℕ, m = 2 ^ k := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  exact ⟨k, hk⟩

theorem exists_pow_two_pow_three_of_dvd_24 {d : ℕ} (h : d ∣ 24) :
    ∃ a b : ℕ, d = 2 ^ a * 3 ^ b := by
  obtain ⟨d1, d2, h1, h2, rfl⟩ := Nat.dvd_mul.1 (show d ∣ 2 ^ 3 * 3 ^ 1 from h)
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 h2
  exact ⟨a, b, rfl⟩

theorem exists_two_pow_mul_three_pow_of_dvd_nine {n c : ℕ} (h : n ∣ 9 * 2 ^ c) :
    ∃ i j : ℕ, n = 2 ^ i * 3 ^ j := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.1 h
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (by simpa using ha : a ∣ 3 ^ 2)
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hb
  exact ⟨i, j, mul_comm _ _⟩

theorem exp_le_of_pow_le {a b c : ℕ} (h : 2 ^ a ≤ 2 ^ b * 2 ^ c) : a ≤ b + c := by
  rw [← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

theorem five_dvd_phi4 (a : ℕ) : 5 ∣ (2 ^ (2 * a + 1)) ^ 2 + 1 := by
  have h : (2 ^ (2 * a + 1)) ^ 2 = 4 * 16 ^ a := by
    rw [← pow_mul, show (2 * a + 1) * 2 = 2 + 4 * a by ring, pow_add, pow_mul]
    norm_num
  have h16 : 16 ^ a % 5 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [h]
  omega

theorem five_pow_mod_twentyFour (j : ℕ) : 5 ^ j % 24 = 1 ∨ 5 ^ j % 24 = 5 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; omega

theorem fld_eq_mod (X o w : ℕ) : Nat.land (Nat.shiftRight X o) (2 ^ w - 1) = X / 2 ^ o % 2 ^ w := by
  change (X >>> o) &&& (2 ^ w - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem four_dvd_of_five_dvd_two_pow_sub_one {d : ℕ} (h : 5 ∣ 2 ^ d - 1) : 4 ∣ d := by
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h1 : 2 ^ d % 5 = 1 := by omega
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ d = 4 * q + r := ⟨d / 4, d % 4, by omega, by omega⟩
  have h2 : 2 ^ (4 * q + r) % 5 = 2 ^ r % 5 := by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [h2] at h1
  interval_cases r <;> simp_all

theorem four_dvd_of_pow_two (m : ℕ) (h : 2 ^ m % 5 = 1) : 4 ∣ m := by
  have h16 : 16 ^ (m / 4) % 5 = 1 := by rw [Nat.pow_mod]; norm_num
  have e2 : 2 ^ m = 16 ^ (m / 4) * 2 ^ (m % 4) := by
    conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul]
    norm_num
  rw [e2, Nat.mul_mod, h16, one_mul, Nat.mod_mod] at h
  have hr : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : m % 4
  · omega
  all_goals simp at h

theorem four_dvd_two_pow {n : ℕ} (hn : 2 ≤ n) : 4 ∣ 2 ^ n := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
  exact pow_dvd_pow 2 hn

theorem four_le_of_three_le_two_pow {f : ℕ} (h : 3 ≤ 2 ^ f) : 4 ≤ 2 ^ f := by
  rcases Nat.lt_or_ge f 2 with hf | hf
  · interval_cases f <;> omega
  · calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf

theorem four_le_two_pow {n : ℕ} (hn : 2 ≤ n) : 4 ≤ 2 ^ n :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)

theorem four_le_two_pow_of_ne_d4n {a : ℕ} (ha : 1 ≤ a) (h : 2 ^ a ≠ 2) : 4 ≤ 2 ^ a := by
  have ha2 : 2 ≤ a := by
    by_contra hlt
    exact h (by rw [show a = 1 by omega, pow_one])
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha2

theorem four_mul_le_four_pow {m : ℕ} (hm : 1 ≤ m) : 4 * m ≤ 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

theorem four_mul_lt_four_pow {n : ℕ} (hn : 2 ≤ n) : 4 * n < 4 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem four_pow_eq (f N : ℕ) : 4 ^ (f * N) = (2 ^ f) ^ (2 * N) := by
  rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  ring_nf

theorem four_pow_mod_five (k : ℕ) : 4 ^ k % 5 = 1 ∨ 4 ^ k % 5 = 4 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

theorem four_sub_one_eq {q : ℕ} (hq : 1 ≤ q) : q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by
  have h4 : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ hq
  have h2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  zify [h4, h2]
  ring

theorem four_sub_one_eq' (q : ℕ) (hq : 1 ≤ q) : q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by
  have h2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  have h4 : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ hq
  zify [h2, h4]
  ring

theorem fp_div_two_pow_xor (a b n : ℕ) : (a ^^^ b) / 2 ^ n = a / 2 ^ n ^^^ b / 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_div_two_pow, Nat.testBit_xor]

theorem gcd_four_two_pow_add_one {n : ℕ} (hn : 1 ≤ n) : Nat.gcd 4 (2 ^ n + 1) = 1 := by
  have h2 : Odd (2 ^ n + 1) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr h2)
  simpa using this

theorem gcd_four_two_pow_sub {n : ℕ} (hn : 1 ≤ n) : Nat.gcd 4 (2 ^ n - 1) = 1 := by
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [Nat.gcd_rec]
  have h4 : (2 ^ n - 1) % 4 = 1 ∨ (2 ^ n - 1) % 4 = 3 := by omega
  rcases h4 with h | h <;> rw [h] <;> norm_num

theorem gcd_ge_three {n g a : ℕ} (hg : 1 ≤ g) (hgn : g ∣ n) (ht2 : 2 ≤ n / g)
    (hper : (2 ^ n - 1) ∣ (2 ^ g - 1) * a) (ha : 0 < a) : 3 ≤ Nat.gcd a (2 ^ n - 1) := by
  obtain ⟨t, rfl⟩ := hgn
  have ht : g * t / g = t := Nat.mul_div_cancel_left t (by omega)
  rw [ht] at ht2
  have h2g : 2 ≤ 2 ^ g := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have hdvd : 2 ^ g - 1 ∣ 2 ^ (g * t) - 1 := by
    have := Nat.sub_dvd_pow_sub_pow (2 ^ g) 1 t
    rwa [one_pow, ← pow_mul] at this
  obtain ⟨gh, hgh⟩ := hdvd
  have hpos : 0 < 2 ^ g - 1 := by omega
  have hghdvd : gh ∣ a := by
    rw [hgh] at hper
    exact (Nat.dvd_of_mul_dvd_mul_left hpos (by simpa [mul_comm] using hper))
  have hghM : gh ∣ 2 ^ (g * t) - 1 := ⟨2 ^ g - 1, by rw [hgh]; ring⟩
  have hgcd : gh ∣ Nat.gcd a (2 ^ (g * t) - 1) := Nat.dvd_gcd hghdvd hghM
  have hgpos : 0 < Nat.gcd a (2 ^ (g * t) - 1) := Nat.gcd_pos_of_pos_left _ ha
  have hle : gh ≤ Nat.gcd a (2 ^ (g * t) - 1) := Nat.le_of_dvd hgpos hgcd
  have h3 : 2 ^ g + 1 ≤ gh := by
    have h4 : (2 ^ g - 1) * (2 ^ g + 1) ≤ (2 ^ g - 1) * gh := by
      rw [← hgh]
      have h5 : 2 ^ (2 * g) ≤ 2 ^ (g * t) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have h6 : (2 ^ g - 1) * (2 ^ g + 1) = 2 ^ (2 * g) - 1 := by
        obtain ⟨y, hy⟩ : ∃ y, 2 ^ g = y + 1 := ⟨2 ^ g - 1, by omega⟩
        rw [pow_mul', pow_two, hy]
        simp only [Nat.add_sub_cancel]
        rw [show (y + 1) * (y + 1) - 1 = y * (y + 2) by
          rw [show (y + 1) * (y + 1) = y * (y + 2) + 1 by ring]; simp]
      rw [h6]
      omega
    exact Nat.le_of_mul_le_mul_left h4 hpos
  omega

theorem gcd_two_two_pow_sub_one {f : ℕ} (hf : 1 ≤ f) : Nat.gcd 2 (2 ^ f - 1) = 1 := by
  have hodd : Odd (2 ^ f - 1) :=
    Nat.Even.sub_odd (Nat.one_le_two_pow) ((Nat.even_pow' (by omega)).mpr even_two) odd_one
  exact Nat.coprime_two_left.mpr hodd

theorem ggA8Nbr_two_pow_mod_seven (k : ℕ) : 2 ^ k % 7 = 2 ^ (k % 3) % 7 := by
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem ggNbrLSideRSExc_four_pow_mod (k : ℕ) : 4 ^ k % 3 = 1 := by
  rw [Nat.pow_mod]
  simp

theorem ggPhanNSAPairAux_card_fun_eq {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a * (a ^ 2 - 1) = b * (b ^ 2 - 1)) :
    a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : a ^ 2 - 1 < b ^ 2 - 1 :=
      Nat.sub_lt_sub_right (Nat.one_le_pow _ _ (by omega)) (Nat.pow_lt_pow_left hlt (two_ne_zero))
    exact absurd h (ne_of_lt (Nat.mul_lt_mul'' hlt h1))
  · have h1 : b ^ 2 - 1 < a ^ 2 - 1 :=
      Nat.sub_lt_sub_right (Nat.one_le_pow _ _ (by omega)) (Nat.pow_lt_pow_left hgt (two_ne_zero))
    exact absurd h (ne_of_gt (Nat.mul_lt_mul'' hgt h1))

theorem ggRemTableBLExc_ne_two {p n : ℕ} (hn : 1 ≤ n) (h : p ∣ 2 ^ n - 1 ∨ p ∣ 2 ^ n + 1) :
    p ≠ 2 := by
  rintro rfl
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rcases h with h | h <;> omega

theorem half_mul_half (s : ℕ) : s / 2 * (s - s / 2) = s ^ 2 / 4 := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' s
  · have h1 : 2 * t / 2 = t := by omega
    have h2 : (2 * t) ^ 2 = 4 * (t * t) := by ring
    rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num), show 2 * t - t = t by omega]
  · have h1 : (2 * t + 1) / 2 = t := by omega
    have h2 : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
    rw [h1, h2, show 2 * t + 1 - t = t + 1 by omega, show t * (t + 1) = t * t + t by ring]
    generalize t * t + t = q
    omega

theorem half_two_pow_eq (n : ℕ) (hn : 1 ≤ n) :
    2 ^ n / 2 = 2 ^ (n - 1) := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega]
  rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem horner_byte (f : ℕ → ℕ) (hf : ∀ c, f c < 256) :
    ∀ (n s k : ℕ), k < n →
      (List.range' s n).foldr (fun c acc => f c + 256 * acc) 0 / 256 ^ k % 256 = f (s + k)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, s, 0, _ => by
    rw [List.range'_succ, List.foldr_cons, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hf s), Nat.add_zero]
  | n + 1, s, k + 1, h => by
    rw [List.range'_succ, List.foldr_cons, pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (hf s), Nat.zero_add,
      horner_byte f hf n (s + 1) k (by omega)]
    congr 1
    omega

theorem horner_lt (f : ℕ → ℕ) (hf : ∀ c, f c < 256) :
    ∀ (n s : ℕ), (List.range' s n).foldr (fun c acc => f c + 256 * acc) 0 < 256 ^ n
  | 0, _ => by simp
  | n + 1, s => by
    rw [List.range'_succ, List.foldr_cons, pow_succ']
    have := horner_lt f hf n (s + 1)
    have := hf s
    omega

theorem id_cube (w : ℕ) : (w + 1) ^ 3 - 1 = w * (w ^ 2 + 3 * w + 3) :=
  Nat.sub_eq_of_eq_add (by ring)

theorem id_four (w : ℕ) : (w + 1) ^ 4 - 1 = w * (w + 2) * (w ^ 2 + 2 * w + 2) :=
  Nat.sub_eq_of_eq_add (by ring)

theorem id_sq (w : ℕ) : (w + 1) ^ 2 - 1 = w * (w + 2) :=
  Nat.sub_eq_of_eq_add (by ring)

theorem iter_two_pow_eq_self {M : Type*} [Monoid M] {x : M} {j : ℕ} (hj : x ^ 2 ^ j = x)
    (a : ℕ) : x ^ 2 ^ (j * a) = x := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hj]

theorem k7_shl (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

theorem kl5_eight_dvd_sq_sub_one {q : ℕ} (hq : q % 2 = 1) : 8 ∣ q ^ 2 - 1 := by
  have h8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  have : q ^ 2 % 8 = 1 := by
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  omega

theorem land_low (x k : ℕ) : x &&& (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k

theorem land_mask (X w : ℕ) : Nat.land X (Nat.sub (Nat.shiftLeft 1 w) 1) = X % 2 ^ w := by
  change X &&& (1 <<< w - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem land_mask64_lt (y : ℕ) : Nat.land y (nat_lit 0xFFFFFFFFFFFFFFFF) < 2 ^ 64 := by
  change y &&& (2 ^ 64 - 1) < _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

theorem land_mod21 (x : ℕ) : Nat.land x 2097151 = x % 2 ^ 21 := by
  rw [show (2097151 : ℕ) = 2 ^ 21 - 1 by norm_num]
  exact Nat.and_two_pow_sub_one_eq_mod x 21

theorem land_two_pow (b u : ℕ) : b &&& 2 ^ u = if b.testBit u then 2 ^ u else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : u = j
  · subst h
    cases hb : b.testBit u <;> simp
  · cases hb : b.testBit u <;> simp [h]

theorem le_expr {p f : ℕ} (h5 : 5 ≤ p ^ f) :
    7200 ≤ (p ^ f * (p ^ (2 * f) - 1) / 2) * (p ^ f * (p ^ (2 * f) - 1)) := by
  have hpow : p ^ (2 * f) = (p ^ f) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [hpow]
  generalize p ^ f = q at h5 ⊢
  have h1 : 24 ≤ q ^ 2 - 1 := by
    have := Nat.pow_le_pow_left h5 2
    omega
  have h2 : 120 ≤ q * (q ^ 2 - 1) := Nat.mul_le_mul h5 h1
  have h3 : 60 ≤ q * (q ^ 2 - 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  exact Nat.mul_le_mul h3 h2

theorem le_mul_of_four_le {q : ℕ} (hq : 4 ≤ q) :
    64 * (15 * 63) ≤ q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 - 1)) := by
  have h1 : 64 ≤ q ^ 3 := by
    calc 64 = 4 ^ 3 := by norm_num
      _ ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
  have h2 : 16 ≤ q ^ 2 := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  exact Nat.mul_le_mul h1 (Nat.mul_le_mul (by omega) (by omega))

theorem le_seven_of_two_pow_dvd {k : ℕ} (h : 2 ^ k ∣ 1814400) : k ≤ 7 := by
  by_contra hk
  have h8 : 2 ^ 8 ∣ 1814400 := (pow_dvd_pow 2 (by omega)).trans h
  exact absurd h8 (by decide)

theorem le_sixteen_or_thirtytwo_of_pow {n k : ℕ} (h : n = 2 ^ k) : n ≤ 16 ∨ 32 ≤ n := by
  subst h
  rcases Nat.lt_or_ge k 5 with hk | hk
  · left
    calc 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 16 := by norm_num
  · right
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

theorem le_sl3Order {n : ℕ} (hn : 2 ≤ n) :
    60480 ≤ (2 ^ n) ^ 3 * ((2 ^ n) ^ 2 - 1) * ((2 ^ n) ^ 3 - 1) := by
  have hq : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h3 : 64 ≤ (2 ^ n) ^ 3 := by
    calc 64 = 4 ^ 3 := by norm_num
      _ ≤ (2 ^ n) ^ 3 := Nat.pow_le_pow_left hq 3
  have h2 : 16 ≤ (2 ^ n) ^ 2 := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hq 2
  calc 60480 = 64 * 15 * 63 := by norm_num
    _ ≤ (2 ^ n) ^ 3 * ((2 ^ n) ^ 2 - 1) * ((2 ^ n) ^ 3 - 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul h3 (by omega)) (by omega)

set_option exponentiation.threshold 600 in
theorem lkg_sh : Nat.shiftLeft 1 576 = 2 ^ 576 := Nat.one_shiftLeft 576

theorem lor_shl {a c o : Nat} (ha : a < 2 ^ o) : Nat.lor a (Nat.shiftLeft c o) = a + c * 2 ^ o := by
  change a ||| c <<< o = _
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]
  ring

theorem lowBit_spec : ∀ w : Nat, w ≠ 0 → ∃ k, w &&& (w ^^^ (w - 1)) = 2 ^ k ∧
    w.testBit k = true ∧ ∀ i < k, w.testBit i = false
  | w, hw => by
    rcases Nat.mod_two_eq_zero_or_one w with he | ho
    · have hw2 : w / 2 ≠ 0 := by omega
      obtain ⟨k, hk1, hk2, hk3⟩ := lowBit_spec (w / 2) hw2
      refine ⟨k + 1, ?_, by rw [Nat.testBit_succ]; exact hk2, fun i hi => ?_⟩
      · apply Nat.eq_of_testBit_eq; intro j
        cases j with
        | zero =>
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_zero w]
          simp [he]
        | succ j =>
          have e1 : (w - 1) / 2 = w / 2 - 1 := by omega
          have h2 := congrArg (fun t => t.testBit j) hk1
          simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow] at h2
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_succ w,
            Nat.testBit_succ (w - 1), e1, h2]
          simp
      · cases i with
        | zero => simp [Nat.testBit_zero, he]
        | succ i => rw [Nat.testBit_succ]; exact hk3 i (by omega)
    · refine ⟨0, ?_, by simp [Nat.testBit_zero, ho], fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      apply Nat.eq_of_testBit_eq; intro j
      cases j with
      | zero =>
        rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_zero w,
          Nat.testBit_zero (w - 1)]
        have : (w - 1) % 2 = 0 := by omega
        simp [ho, this]
      | succ j =>
        rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_succ w,
          Nat.testBit_succ (w - 1)]
        have : (w - 1) / 2 = w / 2 := by omega
        rw [this]; simp

theorem lt_256_two_pow {y : Nat} (h : y < 256) : y < 2 ^ 8 := by norm_num; exact h

theorem lt_of_bits {x S : ℕ} (h : ∀ i, x.testBit i = true → i < S) : x < 2 ^ S :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    cases e : x.testBit i
    · rfl
    · exact absurd (h i e) (by omega)

theorem lt_of_shr {x k : Nat} (h : x >>> k = 0) : x < 2 ^ k := by
  rw [Nat.shiftRight_eq_div_pow] at h
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)).1 h

theorem lt_of_testBit_false {x m : ℕ} (h : x < 2 ^ (m + 1)) (hb : x.testBit m = false) :
    x < 2 ^ m := by
  refine Nat.lt_pow_two_of_testBit x fun i hi => ?_
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · exact hb
  · exact Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) hi))

theorem lt_of_two_pow_lt {k m : ℕ} (h : 2 ^ k < 2 ^ m) : k < m :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).mp h

theorem lt_three_pow_mul_two_pow {t : ℕ} (ht : 3 ≤ t) :
    720 * t < 3 ^ (t * (t - 1)) * 2 ^ (t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h1 : 3 ^ ((t + 1) * (t + 1 - 1)) * 2 ^ (t + 1 - 1) =
        (3 ^ (t * (t - 1)) * 2 ^ (t - 1)) * (3 ^ (2 * t) * 2) := by
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) by ring,
        show m + 1 = m + 1 from rfl, pow_add, pow_succ 2 m]
      ring
    have h2 : 2 ≤ 3 ^ (2 * t) * 2 := by
      have : 1 ≤ 3 ^ (2 * t) := Nat.one_le_pow _ _ (by norm_num)
      omega
    rw [h1]
    calc 720 * (t + 1) ≤ 720 * t * 2 := by omega
      _ < (3 ^ (t * (t - 1)) * 2 ^ (t - 1)) * 2 := by omega
      _ ≤ (3 ^ (t * (t - 1)) * 2 ^ (t - 1)) * (3 ^ (2 * t) * 2) := Nat.mul_le_mul_left _ h2

theorem lt_two_pow_C {n : ℕ} (hn : 3 ≤ n) : n + 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

theorem lv_sq_sub_one (q : ℕ) : q ^ 2 - 1 = (q + 1) * (q - 1) := by
  simpa using Nat.sq_sub_sq q 1

theorem mod_eight_L2 {p : ℕ} (h8 : p % 8 = 3 ∨ p % 8 = 5) :
    p * (p ^ 2 - 1) / 2 % 8 = 4 := by
  have h16 : p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 11 ∨ p % 16 = 13 := by omega
  have hsq : p ^ 2 % 16 = 9 := by
    rw [Nat.pow_mod]
    rcases h16 with h | h | h | h <;> rw [h]
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize p ^ 2 = t at hsq hp1
  have h2 : 2 ∣ t - 1 := by omega
  rw [Nat.mul_div_assoc _ h2, Nat.mul_mod]
  have h3 : (t - 1) / 2 % 8 = 4 := by omega
  rw [h3]
  rcases h8 with h | h <;> rw [h]

theorem mod_eq_of_spread {S : ℕ} (hS : ∀ k, S.testBit k = true → k % 78 = 0) :
    S % 2 ^ 78 = if S.testBit 0 then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · cases h : S.testBit 0 <;> simp
  · have h1 : (if S.testBit 0 then 1 else 0 : ℕ).testBit i = false := by
      split_ifs
      · exact Nat.testBit_lt_two_pow (by
          calc (1 : ℕ) < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi)
      · simp
    rw [h1]
    by_cases h2 : i < 78
    · have h3 : S.testBit i = false := by
        by_contra h
        have := hS i (by simpa using h)
        omega
      simp [h3]
    · simp [h2]

theorem mod_five_of_sq {p : ℕ} (h : p ^ 2 % 5 = 1) : p % 5 = 1 ∨ p % 5 = 4 := by
  have h1 := Nat.pow_mod p 2 5
  have h2 : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : p % 5 <;> simp_all

theorem mod_four_of_dvd_five {f : ℕ} (h : 5 ∣ 2 ^ f + 1) : f % 4 = 2 := by
  rw [← ZMod.natCast_eq_zero_iff] at h
  push_cast at h
  rw [pow_eq_pow_mod f (show (2 : ZMod 5) ^ 4 = 1 by decide)] at h
  have h4 : f % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hf : f % 4 <;> first | rfl | exact absurd h (by decide)

theorem mod_succ_xor (i m : ℕ) :
    i % 2 ^ (m + 1) = if i.testBit m then i % 2 ^ m ^^^ 2 ^ m else i % 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  split_ifs with h
  · rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy j m with hj | rfl | hj
    · simp [hj, Nat.lt_succ_of_lt hj, hj.ne']
    · simp [h]
    · simp [hj.ne, show ¬ j < m from by omega, show ¬ j < m + 1 from by omega]
  · rw [Nat.testBit_mod_two_pow]
    rcases lt_trichotomy j m with hj | rfl | hj
    · simp [hj, Nat.lt_succ_of_lt hj]
    · simp [h]
    · simp [show ¬ j < m from by omega, show ¬ j < m + 1 from by omega]

theorem mod_three_eq_two {p f : ℕ} (hf : 1 ≤ f) (hq : (p ^ f) % 3 = 2) : p % 3 = 2 := by
  have h3 : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod] at hq
  interval_cases hp : p % 3
  · rw [Nat.zero_pow (by omega)] at hq
    omega
  · rw [Nat.one_pow] at hq
    omega
  · rfl

theorem mod_two_pow_succ_xor (c n : Nat) :
    c % 2 ^ (n + 1) = c % 2 ^ n ^^^ (if c.testBit n then 2 ^ n else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_mod_two_pow]
  rcases Nat.lt_trichotomy i n with h | rfl | h
  · have h1 : i < n + 1 := by omega
    split <;> simp [h, h1, Nat.ne_of_gt h]
  · split <;> simp_all
  · have h1 : ¬ i < n + 1 := by omega
    have h2 : ¬ i < n := by omega
    split <;> simp [h1, h2, Nat.ne_of_lt h]

theorem mul_eq_of_spread (a S : ℕ) :
    a * S = 2 ^ 78 * (a * (S / 2 ^ 78)) + a * (S % 2 ^ 78) := by
  conv_lhs => rw [← Nat.div_add_mod S (2 ^ 78)]
  ring

theorem mul_le_pow_add {Q a b k m : ℕ} (ha : a ≤ Q ^ k) (hb : b ≤ Q ^ m) : a * b ≤ Q ^ (k + m) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem mul_le_pow_of_two_le {p : ℕ} (hp : 2 ≤ p) (j : ℕ) : p * j ≤ p ^ j := by
  cases j with
  | zero => simp
  | succ i =>
    have h1 : i < p ^ i := Nat.lt_pow_self (by omega)
    rw [pow_succ, mul_comm (p ^ i) p]
    exact Nat.mul_le_mul_left p h1

theorem mul_sq_sub_one {x : ℕ} (hx : 1 ≤ x) : x * (x ^ 2 - 1) = (x - 1) * x * (x + 1) := by
  have h2 : 1 ≤ x ^ 2 := Nat.one_le_pow _ _ (by omega)
  zify [hx, h2]
  ring

theorem mul_sq_sub_one_mono {a b : ℕ} (h : a ≤ b) : a * (a ^ 2 - 1) ≤ b * (b ^ 2 - 1) :=
  Nat.mul_le_mul h (Nat.sub_le_sub_right (Nat.pow_le_pow_left h 2) 1)

theorem mul_sub_one_add_one_lt_pow {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) : m * (q - 1) + 1 < q ^ m := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have h1 : r + 2 - 1 = r + 1 := by omega
  rw [h1]
  induction m, hm using Nat.le_induction with
  | base => nlinarith
  | succ m hm ih =>
    rw [pow_succ]
    have h2 : (m * (r + 1) + 2) * (r + 2) ≤ (r + 2) ^ m * (r + 2) :=
      Nat.mul_le_mul_right _ ih
    nlinarith [Nat.zero_le (m * r * r), Nat.zero_le (m * r), Nat.zero_le m]

theorem n360_lt : (360 : ℕ) < 2 ^ 32 := by norm_num

theorem ne_40320 (q : ℕ) : q * (q ^ 2 - 1) ≠ 40320 := by
  rcases Nat.lt_or_ge q 35 with h | h
  · interval_cases q <;> norm_num
  · have h1 : 1224 ≤ q ^ 2 - 1 := by
      have : 35 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h 2
      omega
    have h2 : 35 * 1224 ≤ q * (q ^ 2 - 1) := Nat.mul_le_mul h h1
    omega

theorem ne_two_of_dvd_two_pow_sub_one {p f : ℕ} (hf : 1 ≤ f) (hpq : p ∣ 2 ^ f - 1) : p ≠ 2 := by
  rintro rfl
  have h1 : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
  have h2 := Nat.dvd_sub h1 hpq
  rw [Nat.sub_sub_self (Nat.one_le_two_pow)] at h2
  exact absurd (Nat.le_of_dvd one_pos h2) (by norm_num)

theorem ne_two_of_pow_mod_four {p f : ℕ} (hf : 1 ≤ f) (h : p ^ f % 4 = 3 ∨ p ^ f % 4 = 1) :
    p ≠ 2 := by
  rintro rfl
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [pow_succ] at h
  omega

theorem nine_dvd_of_three_dvd {n : ℕ} (h3 : 3 ∣ 2 ^ n + 1) (hn : 3 ∣ n) : 9 ∣ 2 ^ n + 1 := by
  obtain ⟨m, rfl⟩ := hn
  have e8 : 2 ^ (3 * m) = 8 ^ m := by rw [pow_mul]; norm_num
  rw [e8] at h3 ⊢
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
  · exfalso
    have h1 : 8 ^ m % 3 = 1 := by
      rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    omega
  · simpa using Odd.nat_add_dvd_pow_add_pow 8 1 hodd

theorem nine_dvd_pow_six_sub_one {s : ℕ} (hs : ¬ 3 ∣ s) : 9 ∣ s ^ 6 - 1 := by
  have h3 : s % 3 ≠ 0 := fun h => hs (Nat.dvd_of_mod_eq_zero h)
  have hcases : s % 9 = 1 ∨ s % 9 = 2 ∨ s % 9 = 4 ∨ s % 9 = 5 ∨ s % 9 = 7 ∨ s % 9 = 8 := by
    omega
  apply Nat.dvd_of_mod_eq_zero
  apply Nat.sub_mod_eq_zero_of_mod_eq
  rw [Nat.pow_mod]
  rcases hcases with h | h | h | h | h | h <;> norm_num [h]

theorem no_cube_four (x : ℕ) : x ^ 3 ≠ 4 := by
  intro h
  have hx : x ≤ 4 := by
    by_contra hx
    have : 5 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  interval_cases x <;> norm_num at h

theorem not_dvd_two_pow_add_two {n i j : ℕ} (hn : 3 ≤ n) (hi : i < n) (hj : j < n) :
    ¬ (2 ^ n - 1) ∣ 2 ^ i + 2 ^ j := by
  rintro ⟨m, hm⟩
  have h8 : 8 ≤ 2 ^ n := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hi' : 2 ^ i ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hj' : 2 ^ j ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 0 < 2 ^ i := by positivity
  have hpos' : 0 < 2 ^ j := by positivity
  have hm1 : m = 1 := by
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · interval_cases m
      · omega
      · rfl
    · have : (2 ^ n - 1) * 2 ≤ (2 ^ n - 1) * m := Nat.mul_le_mul_left _ hm2
      omega
  subst hm1
  rw [mul_one] at hm
  have key : ∀ k : ℕ, 2 ≤ k → 4 ∣ 2 ^ k := fun k hk => by
    have h := Nat.pow_dvd_pow 2 hk
    norm_num at h
    exact h
  obtain ⟨d, hd⟩ := key n (by omega)
  rcases Nat.lt_or_ge i 2 with hi2 | hi2 <;> rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · interval_cases i <;> interval_cases j <;> simp at hm <;> omega
  · obtain ⟨c, hc⟩ := key j hj2
    interval_cases i <;> simp at hm <;> omega
  · obtain ⟨c, hc⟩ := key i hi2
    interval_cases j <;> simp at hm <;> omega
  · obtain ⟨c, hc⟩ := key i hi2
    obtain ⟨c', hc'⟩ := key j hj2
    omega

theorem not_five_dvd (m : ℕ) : ¬ 5 ∣ 168 * 2 ^ m := by
  intro h
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp h with h1 | h1
  · norm_num at h1
  · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h1
    norm_num at this

theorem not_five_dvd_two_pow (f : ℕ) : ¬ 5 ∣ 2 ^ f := fun h =>
  absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).1
    (Nat.prime_five.dvd_of_dvd_pow h)) (by norm_num)

theorem not_five_dvd_two_pow_sub_one (a : ℕ) : ¬ 5 ∣ 2 ^ (2 * a + 1) - 1 := by
  have h : 2 ^ (2 * a + 1) % 5 = 2 ∨ 2 ^ (2 * a + 1) % 5 = 3 := by
    induction a with
    | zero => simp
    | succ k ih =>
      have : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
        ring
      omega
  have hpos : 0 < 2 ^ (2 * a + 1) := by positivity
  omega

theorem not_nine_dvd (r : ℕ) : ¬ 9 ∣ 168 * 2 ^ r := by
  intro h
  have hc : Nat.Coprime 9 (2 ^ r) := Nat.Coprime.pow_right r (by norm_num)
  have := hc.dvd_of_dvd_mul_right h
  omega

theorem not_seven_dvd_two_pow_add_one (f : ℕ) : ¬ 7 ∣ 2 ^ f + 1 := by
  have h : 2 ^ f % 7 = 1 ∨ 2 ^ f % 7 = 2 ∨ 2 ^ f % 7 = 4 := by
    induction f with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; omega
  intro hd
  generalize 2 ^ f = x at h hd
  omega

theorem not_six_eq_three : ¬(6 = 3 ∧ 2 ^ 1 = 2) := by norm_num

theorem not_sixteen_dvd {p : ℕ} (hp8 : p % 8 = 3 ∨ p % 8 = 5) : ¬ 16 ∣ p * (p ^ 2 - 1) := by
  have h16 : p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 11 ∨ p % 16 = 13 := by omega
  have hsq : p ^ 2 % 16 = 9 := by
    rw [Nat.pow_mod]
    rcases h16 with h | h | h | h <;> rw [h]
  have h1 : (p ^ 2 - 1) % 16 = 8 := by
    generalize p ^ 2 = q at hsq ⊢
    omega
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, h1]
  rcases h16 with h | h | h | h <;> rw [h] <;> norm_num

theorem not_three_dvd_card_centralizer (a : ℕ) :
    ¬ 3 ∣ (2 ^ (2 * a + 1)) ^ 12 * (2 ^ (2 * a + 1) - 1) * ((2 ^ (2 * a + 1)) ^ 2 + 1) := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff _ 3).2 h
  have h2 : (2 : ZMod 3) ^ (2 * a + 1) = 2 := by
    rw [pow_succ, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]
  push_cast [Nat.cast_sub Nat.one_le_two_pow] at h'
  rw [h2] at h'
  exact absurd h' (by decide)

theorem not_three_dvd_sq_add_one {q : ℕ} (hq : ¬ 3 ∣ q) : ¬ 3 ∣ q ^ 2 + 1 := by
  have h : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases h with h | h <;> simp [Nat.dvd_iff_mod_eq_zero, Nat.pow_mod, Nat.add_mod, h]

theorem not_three_dvd_succ {f : ℕ} (h5 : 5 ∣ 2 ^ f + 1) : ¬ 3 ∣ 2 ^ f + 1 := by
  have key : ∀ n : ℕ, 2 ^ n % 15 = 1 ∨ 2 ^ n % 15 = 2 ∨ 2 ^ n % 15 = 4 ∨ 2 ^ n % 15 = 8 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have := key f
  omega

theorem not_three_dvd_suzuki_order (a : ℕ) :
    ¬ 3 ∣ (2 ^ (2 * a + 1)) ^ 2 * (2 ^ (2 * a + 1) - 1) * ((2 ^ (2 * a + 1)) ^ 2 + 1) := by
  have hq : 2 ^ (2 * a + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  generalize 2 ^ (2 * a + 1) = q at hq ⊢
  have hq2 : q ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, hq]
  generalize q ^ 2 = q2 at hq2 ⊢
  intro h
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
  · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h <;> omega
  · omega

theorem not_three_dvd_three_pow_sub_one {f : ℕ} (hf : 1 ≤ f) : ¬ 3 ∣ 3 ^ f - 1 := by
  intro h
  have h1 : 3 ∣ 3 ^ f := dvd_pow_self 3 (by omega)
  have h2 : 1 ≤ 3 ^ f := Nat.one_le_pow _ _ (by norm_num)
  omega

theorem not_three_dvd_two_pow (f : ℕ) : ¬ 3 ∣ 2 ^ f := fun h =>
  absurd (Nat.prime_three.dvd_of_dvd_pow h) (by norm_num)

theorem not_three_dvd_two_pow_odd_sub_one (a : ℕ) : ¬ 3 ∣ 2 ^ (2 * a + 1) - 1 := by
  have h4 : 4 ^ a % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h2 : 2 ^ (2 * a + 1) = 2 * 4 ^ a := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  have hpos : 0 < 4 ^ a := by positivity
  rw [h2]
  omega

theorem not_two_dvd_sq_sub_one {s : ℕ} (hs : 2 ∣ s) (hs1 : 1 ≤ s) : ¬ 2 ∣ s ^ 2 - 1 := by
  obtain ⟨c, rfl⟩ := hs
  have h1 : (2 * c) ^ 2 = 4 * c ^ 2 := by ring
  have hc : 1 ≤ c := by omega
  have h2 : 1 ≤ c ^ 2 := Nat.one_le_pow _ _ hc
  rw [h1]
  generalize c ^ 2 = u at *
  omega

theorem not_two_dvd_two_pow_sub_one {k : ℕ} (hk : 0 < k) : ¬ 2 ∣ 2 ^ k - 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [pow_succ]
  have : 1 ≤ 2 ^ (0 + j) := Nat.one_le_two_pow
  omega

theorem not_two_pow_mod_nine {n : ℕ} (hn3 : ¬ 3 ∣ n) : ¬ (2 ^ n % 9 = 1 ∨ 2 ^ n % 9 = 8) := by
  have h6 : 2 ^ n % 9 = 2 ^ (n % 6) % 9 := by
    conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have : n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases this with h | h | h | h <;> rw [h6, h] <;> norm_num

theorem od_nine_dvd_cube_add_one {t : ℕ} (h : 3 ∣ t ^ 3 + 1) : 9 ∣ t ^ 3 + 1 := by
  have h9 : t ^ 3 % 9 = 0 ∨ t ^ 3 % 9 = 1 ∨ t ^ 3 % 9 = 8 := by
    have : t % 9 < 9 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    interval_cases t % 9 <;> simp
  omega

theorem odd_psl_not_dvd_eight (q : ℕ) (h : q % 8 = 3 ∨ q % 8 = 5) :
    ¬ 8 ∣ q * (q ^ 2 - 1) / 2 := by
  intro hd
  have hq1 : 1 ≤ q := by omega
  have h16 : q ^ 2 % 16 = 9 := by
    have : q % 16 = 3 ∨ q % 16 = 5 ∨ q % 16 = 11 ∨ q % 16 = 13 := by omega
    rcases this with h | h | h | h <;> simp [pow_two, Nat.mul_mod, h]
  obtain ⟨k, hk⟩ : ∃ k, q ^ 2 - 1 = 16 * k + 8 := ⟨q ^ 2 / 16 - 0, by omega⟩
  have hq2 : Odd q := by rw [Nat.odd_iff]; omega
  have hmul : q * (q ^ 2 - 1) / 2 = 4 * (q * (2 * k + 1)) := by
    rw [hk]
    have : q * (16 * k + 8) = 2 * (4 * (q * (2 * k + 1))) := by ring
    rw [this]; simp
  rw [hmul] at hd
  have h2 : 2 ∣ q * (2 * k + 1) := by
    have : 4 * 2 ∣ 4 * (q * (2 * k + 1)) := by simpa using hd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
  have hodd : Odd (q * (2 * k + 1)) := hq2.mul (by simp)
  have := (Nat.odd_iff.mp hodd)
  omega

theorem one_le_of_five_le_pow {p k : ℕ} (h5 : 5 ≤ p ^ k) : 1 ≤ k :=
  Nat.pos_of_ne_zero fun h => by simp [h] at h5

theorem ordRee_mod_sixteen {a : ℕ} (ha : a % 16 = 3 ∨ a % 16 = 11) :
    (a ^ 3 * (a ^ 3 + 1) * (a - 1)) % 16 = 8 := by
  rcases ha with ha | ha
  · have h1 : (a - 1) % 16 = 2 := by omega
    simp [Nat.mul_mod, Nat.pow_mod, Nat.add_mod, ha, h1]
  · have h1 : (a - 1) % 16 = 10 := by omega
    simp [Nat.mul_mod, Nat.pow_mod, Nat.add_mod, ha, h1]

theorem ordSU3_mono {a b : ℕ} (h : a ≤ b) :
    a ^ 3 * ((a ^ 2 - 1) * (a ^ 3 + 1)) ≤ b ^ 3 * ((b ^ 2 - 1) * (b ^ 3 + 1)) :=
  Nat.mul_le_mul (Nat.pow_le_pow_left h 3) (Nat.mul_le_mul
    (Nat.sub_le_sub_right (Nat.pow_le_pow_left h 2) 1)
    (Nat.add_le_add_right (Nat.pow_le_pow_left h 3) 1))

theorem ordSp4_mono {a b : ℕ} (h : a ≤ b) :
    a ^ 4 * ((a ^ 2 - 1) * (a ^ 4 - 1)) ≤ b ^ 4 * ((b ^ 2 - 1) * (b ^ 4 - 1)) :=
  Nat.mul_le_mul (Nat.pow_le_pow_left h 4) (Nat.mul_le_mul
    (Nat.sub_le_sub_right (Nat.pow_le_pow_left h 2) 1)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_left h 4) 1))

theorem outerResidual_sq_sub_one {a : ℕ} (ha : 1 ≤ a) : a ^ 2 - 1 = (a - 1) * (a + 1) := by
  zify [ha, show 1 ≤ a ^ 2 from Nat.one_le_pow _ _ ha]
  ring

theorem pow_add_one_le {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : q ^ k + 1 ≤ q ^ (k + 1) := by
  rw [pow_succ]
  have := Nat.one_le_pow k q (by omega)
  nlinarith

theorem pow_dvd_mul_div {q a P d : ℕ} (hd : d ∣ P) : q ^ a ∣ q ^ a * P / d := by
  rw [Nat.mul_div_assoc _ hd]
  exact dvd_mul_right _ _

theorem pow_eq_of_mul_odd {a b u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b := by
  wlog hab : a ≤ b generalizing a b u v
  · exact (this hv hu h.symm (by omega)).symm
  by_contra hne
  have hlt : a < b := lt_of_le_of_ne hab hne
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have h2 : 2 ^ a * u = 2 ^ a * (2 ^ (k + 1) * v) := by
    rw [h]; ring
  have h3 : u = 2 ^ (k + 1) * v := Nat.eq_of_mul_eq_mul_left (by positivity) h2
  have : 2 ∣ u := by
    rw [h3]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  omega

theorem pow_four_pow_eq {X : Type*} [Monoid X] {s : X} (hs : s ^ 3 = 1) (k : ℕ) :
    s ^ (4 ^ k) = s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, show 4 = 3 + 1 by rfl, pow_succ, hs, one_mul]

theorem pow_four_sub_one (p : ℕ) : p ^ 4 - 1 = (p ^ 2 + 1) * (p ^ 2 - 1) := by
  have := Nat.sq_sub_sq (p ^ 2) 1
  rw [← pow_mul] at this
  simpa using this

theorem pow_mod_eq_pow_mod_mod {a m n : ℕ} (h : a ^ n % m = 1) (p : ℕ) :
    a ^ p % m = a ^ (p % n) % m := by
  conv_lhs => rw [← Nat.div_add_mod p n, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h]
  rw [one_pow, Nat.mod_mul_mod, one_mul, Nat.mod_mod]

theorem pow_pow_eq_self_of_pow_eq {M : Type*} [Monoid M] {c : M} {m : ℕ} (h : c ^ m = c)
    (j : ℕ) : c ^ (m ^ j) = c := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, h]

theorem pow_six_sub_one (r : ℕ) : r ^ 6 - 1 = (r ^ 2 - 1) * (r ^ 4 + r ^ 2 + 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have h1 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  have h2 : 1 ≤ r ^ 6 := Nat.one_le_pow _ _ hr
  zify [h1, h2]
  ring

theorem pow_sub_pow_eq_mul {Q d i : ℕ} (h : i ≤ d) : Q ^ d - Q ^ i = Q ^ i * (Q ^ (d - i) - 1) := by
  rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' h]

theorem pow_three_mod_sixteen (k : ℕ) :
    3 ^ (2 * k + 1) % 16 = 3 ∨ 3 ^ (2 * k + 1) % 16 = 11 := by
  induction k with
  | zero => left; norm_num
  | succ k ih =>
    have : 3 ^ (2 * (k + 1) + 1) = 9 * 3 ^ (2 * k + 1) := by ring
    omega

theorem pow_two_eq_of_odd {a c i j : ℕ} (hi : ¬ 2 ∣ i) (hj : ¬ 2 ∣ j)
    (h : 2 ^ a * i = 2 ^ c * j) : a = c := by
  have hi0 : i ≠ 0 := fun h0 => hi (h0 ▸ dvd_zero 2)
  have hj0 : j ≠ 0 := fun h0 => hj (h0 ▸ dvd_zero 2)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := congrArg (multiplicity 2) h
  rw [Nat.multiplicity_mul (by positivity) hi0, Nat.multiplicity_mul (by positivity) hj0,
    Nat.multiplicity_prime_pow, Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hi,
    multiplicity_eq_zero_of_not_dvd hj] at h1
  simpa using h1

theorem pow_two_eq_two {f : ℕ} (h : 2 ^ f = 2) : f = 1 :=
  Nat.pow_right_injective (le_refl 2) (by simpa using h)

theorem prime_ne_two_of_dvd_two_pow_add_one {n p : ℕ} (hn : 1 ≤ n) (hp : p ∣ 2 ^ n + 1) : p ≠ 2 := by
  rintro rfl
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  exact absurd ((Nat.dvd_add_right h2).mp hp) (by norm_num)

theorem ps_land (x n : ℕ) : Nat.land x (2 ^ n - 1) = x % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod x n

theorem psl2_ge {q : ℕ} (hq : 11 ≤ q) : 660 ≤ q * (q ^ 2 - 1) / 2 := by
  have h1 : 121 ≤ q ^ 2 := by nlinarith
  have h2 : 11 * 120 ≤ q * (q ^ 2 - 1) := Nat.mul_le_mul hq (by omega)
  omega

theorem q_eq_of_card {q₁ q₂ : ℕ} (h5₁ : 5 ≤ q₁) (h5₂ : 5 ≤ q₂)
    (h : q₁ * (q₁ ^ 2 - 1) = q₂ * (q₂ ^ 2 - 1)) : q₁ = q₂ := by
  have hq1 : 1 ≤ q₁ ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hq2 : 1 ≤ q₂ ^ 2 := Nat.one_le_pow _ _ (by omega)
  zify [hq1, hq2] at h
  have h1 : ((q₁ : ℤ) - q₂) * ((q₁ : ℤ) ^ 2 + q₁ * q₂ + (q₂ : ℤ) ^ 2 - 1) = 0 := by
    linear_combination h
  have h2 : (0 : ℤ) < (q₁ : ℤ) ^ 2 + q₁ * q₂ + (q₂ : ℤ) ^ 2 - 1 := by
    have : (5 : ℤ) ≤ q₁ := by exact_mod_cast h5₁
    have : (5 : ℤ) ≤ q₂ := by exact_mod_cast h5₂
    nlinarith
  rcases mul_eq_zero.1 h1 with h3 | h3
  · exact_mod_cast sub_eq_zero.1 h3
  · exact absurd h3 h2.ne'

theorem ree_order_lt {x y : ℕ} (hx : 2 ≤ x) (hxy : x < y) :
    x ^ 3 * (x ^ 3 + 1) * (x - 1) < y ^ 3 * (y ^ 3 + 1) * (y - 1) := by
  have h1 : x ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hxy.le 3
  have h2 : x ^ 3 * (x ^ 3 + 1) ≤ y ^ 3 * (y ^ 3 + 1) := Nat.mul_le_mul h1 (by omega)
  have h3 : 0 < y ^ 3 * (y ^ 3 + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  calc x ^ 3 * (x ^ 3 + 1) * (x - 1) ≤ y ^ 3 * (y ^ 3 + 1) * (x - 1) :=
        Nat.mul_le_mul_right _ h2
    _ < y ^ 3 * (y ^ 3 + 1) * (y - 1) := (Nat.mul_lt_mul_left h3).2 (by omega)

theorem rest_sq_sub_one_dvd (q j : ℕ) : q ^ 2 - 1 ∣ q ^ (2 * j) - 1 := by
  have h := Nat.sub_dvd_pow_sub_pow (q ^ 2) 1 j
  rwa [one_pow, ← pow_mul] at h

theorem rest_three_dvd_sq_sub_one {q : ℕ} (hq3 : ¬ 3 ∣ q) : 3 ∣ q ^ 2 - 1 := by
  have hmod : q % 3 = 1 ∨ q % 3 = 2 := by omega
  have hsq : q ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases hmod with h | h <;> simp [h]
  omega

theorem rest_two_pow_mod_seven {m : ℕ} (h3 : ¬ 3 ∣ m) : 2 ^ m % 7 = 2 ∨ 2 ^ m % 7 = 4 := by
  have hr : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have e : 2 ^ m = 8 ^ (m / 3) * 2 ^ (m % 3) := by
    conv_lhs => rw [← Nat.div_add_mod m 3]
    rw [pow_add, pow_mul]
    norm_num
  have h8 : 8 ^ (m / 3) % 7 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [e, Nat.mul_mod, h8, one_mul, Nat.mod_mod]
  rcases hr with h | h <;> rw [h] <;> norm_num

theorem sh_div (x n : ℕ) : Nat.shiftRight x n = x / 2 ^ n := Nat.shiftRight_eq_div_pow x n

theorem shl_one (r : Nat) : Nat.shiftLeft 1 r = 2 ^ r := Nat.one_shiftLeft r

theorem shl_plane_lt {S x c n : ℕ} (hx : x < 2 ^ S) (hc : c < n) :
    Nat.shiftLeft x (c * S) < 2 ^ (n * S) := by
  change x <<< (c * S) < _
  rw [Nat.shiftLeft_eq]
  have h1 : (c + 1) * S ≤ n * S := Nat.mul_le_mul_right S hc
  calc x * 2 ^ (c * S) < 2 ^ S * 2 ^ (c * S) := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    _ = 2 ^ ((c + 1) * S) := by rw [← Nat.pow_add, Nat.succ_mul, Nat.add_comm]
    _ ≤ 2 ^ (n * S) := Nat.pow_le_pow_right (by decide) h1

theorem shr_enc {cnt M : Nat} (h : cnt < 2 ^ 20) : Nat.shiftRight (cnt + 2 ^ 20 * M) 20 = M := by
  change (cnt + 2 ^ 20 * M) >>> 20 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h,
    Nat.zero_add]

theorem six_dvd_of_nine_dvd_two_pow_sub_one {m : ℕ} (h : 9 ∣ 2 ^ m - 1) : 6 ∣ m := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : 2 ^ m % 9 = 1 := by omega
  have h3 : 2 ^ m % 9 = 2 ^ (m % 6) % 9 := by
    conv_lhs => rw [← Nat.div_add_mod m 6, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [h3] at h2
  have h4 : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h5 : m % 6 = 0 := by
    interval_cases hr : m % 6 <;> simp_all
  omega

theorem sixteen_dvd_of_mod_eight {p : ℕ} (h : p % 8 = 1 ∨ p % 8 = 7) : 16 ∣ p * (p ^ 2 - 1) := by
  have h16 : p % 16 = 1 ∨ p % 16 = 7 ∨ p % 16 = 9 ∨ p % 16 = 15 := by omega
  have hsq : p ^ 2 % 16 = 1 := by
    rcases h16 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hle : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  exact Dvd.dvd.mul_left (by omega) p

theorem sixteen_dvd_pow_mul {k : ℕ} (hk : 4 ≤ k) (a : ℕ) : 16 ∣ 2 ^ k * a :=
  Dvd.dvd.mul_right ((show (16 : ℕ) = 2 ^ 4 by norm_num) ▸ pow_dvd_pow 2 hk) _

theorem sixteen_dvd_prod_add {q : ℕ} (hq : q % 2 = 1) :
    16 ∣ q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
  have h2 : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
    have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  have h3 : (2 * m + 1) ^ 3 + 1 = 2 * (4 * m ^ 3 + 6 * m ^ 2 + 3 * m + 1) := by ring
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
  rw [h2, h3, hk]
  exact ⟨(2 * m + 1) ^ 3 * (k * (4 * m ^ 3 + 6 * m ^ 2 + 3 * m + 1)), by ring⟩

theorem sixteen_dvd_prod_sub {q : ℕ} (hq : q % 2 = 1) :
    16 ∣ q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
  have h2 : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
    have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  have h3 : (2 * m + 1) ^ 3 - 1 = 2 * (4 * m ^ 3 + 6 * m ^ 2 + 3 * m) := by
    have : (2 * m + 1) ^ 3 = 2 * (4 * m ^ 3 + 6 * m ^ 2 + 3 * m) + 1 := by ring
    omega
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
  rw [h2, h3, hk]
  exact ⟨(2 * m + 1) ^ 3 * (k * (4 * m ^ 3 + 6 * m ^ 2 + 3 * m)), by ring⟩

theorem sixteen_dvd_sq_sub_one {q : ℕ} (h8 : q % 8 = 1 ∨ q % 8 = 7) : 16 ∣ q ^ 2 - 1 := by
  have h16 : q % 16 = 1 ∨ q % 16 = 7 ∨ q % 16 = 9 ∨ q % 16 = 15 := by omega
  have hq1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hsq : q ^ 2 % 16 = 1 := by
    rw [Nat.pow_mod]
    rcases h16 with h | h | h | h <;> rw [h]
  omega

theorem sl2_card_ge {q : ℕ} (h5 : 5 ≤ q) : 120 ≤ q * (q ^ 2 - 1) := by
  have h1 : 25 ≤ q ^ 2 := by nlinarith
  have h2 : 24 ≤ q ^ 2 - 1 := by omega
  calc 120 = 5 * 24 := by norm_num
    _ ≤ q * (q ^ 2 - 1) := Nat.mul_le_mul h5 h2

theorem sl2_ne (n : ℕ) : 2 ^ n * ((2 ^ n) ^ 2 - 1) ≠ 6048 := by
  intro h
  rcases Nat.lt_or_ge n 5 with hn | hn
  · interval_cases n <;> norm_num at h
  · have hq : 32 ≤ 2 ^ n := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h2 : 32 ^ 2 - 1 ≤ (2 ^ n) ^ 2 - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_left hq 2) 1
    have h3 := Nat.mul_le_mul hq h2
    omega

theorem sl3_card_ge {m : ℕ} (hm : 3 ≤ m) :
    16482816 ≤ (2 ^ m) ^ 3 * (((2 ^ m) ^ 2 - 1) * ((2 ^ m) ^ 3 - 1)) := by
  have h8 : 8 ≤ 2 ^ m := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  generalize 2 ^ m = x at h8 ⊢
  have h1 : 512 ≤ x ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left h8 3)
  have h2 : 64 ≤ x ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left h8 2)
  have h3 : 63 ≤ x ^ 2 - 1 := by omega
  have h4 : 511 ≤ x ^ 3 - 1 := by omega
  calc 16482816 = 512 * (63 * 511) := by norm_num
    _ ≤ x ^ 3 * ((x ^ 2 - 1) * (x ^ 3 - 1)) := Nat.mul_le_mul h1 (Nat.mul_le_mul h3 h4)

theorem sl3_ne (n : ℕ) : (2 ^ n) ^ 3 * (((2 ^ n) ^ 2 - 1) * ((2 ^ n) ^ 3 - 1)) ≠ 6048 := by
  intro h
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num at h
  · have hq : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h1 : 4 ^ 3 ≤ (2 ^ n) ^ 3 := Nat.pow_le_pow_left hq 3
    have h2 : 4 ^ 2 - 1 ≤ (2 ^ n) ^ 2 - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_left hq 2) 1
    have h3 : 4 ^ 3 - 1 ≤ (2 ^ n) ^ 3 - 1 := Nat.sub_le_sub_right h1 1
    have h4 := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    omega

theorem sl3a_lt {Q : ℕ} (hQ : 2 ≤ Q) : Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 - 1)) < Q ^ 8 := by
  have h2 : Q ^ 2 - 1 < Q ^ 2 := Nat.sub_lt (by positivity) one_pos
  have h3 : Q ^ 3 - 1 < Q ^ 3 := Nat.sub_lt (by positivity) one_pos
  calc Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 - 1)) < Q ^ 3 * (Q ^ 2 * Q ^ 3) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' h2 h3) (by positivity)
    _ = Q ^ 8 := by ring

theorem sl3b_lt {p : ℕ} (hp : 2 ≤ p) : p ^ 3 * ((p ^ 2 - 1) * (p ^ 3 + 1)) < p ^ 8 := by
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h5 : p ^ 5 < p ^ 6 := Nat.pow_lt_pow_right hp (by norm_num)
  have h5' : (p : ℤ) ^ 5 < (p : ℤ) ^ 6 := by exact_mod_cast h5
  have h3 : (0 : ℤ) ≤ (p : ℤ) ^ 3 := by positivity
  zify [h1]
  nlinarith [h5', h3]

theorem small_ord_ne_20160 (q : ℕ) : q * (q ^ 2 - 1) / 2 ≠ 20160 := by
  intro h
  rcases Nat.lt_or_ge q 35 with hq | hq
  · interval_cases q <;> norm_num at h
  · have h1 : 35 * (35 ^ 2 - 1) ≤ q * (q ^ 2 - 1) :=
      Nat.mul_le_mul hq (Nat.sub_le_sub_right (Nat.pow_le_pow_left hq 2) 1)
    have h2 := Nat.div_le_div_right (c := 2) h1
    norm_num at h2
    omega

theorem sq_eq_imp {n m : ℕ} (h : n ^ 2 = m ^ 2) : n = m :=
  Nat.pow_left_injective (by norm_num) h

theorem sq_mod_sixteen {p : ℕ} (hp : p % 8 = 3 ∨ p % 8 = 5) : p ^ 2 % 16 = 9 := by
  have : p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 11 ∨ p % 16 = 13 := by omega
  rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]

theorem sq_mod_sixteen_of_mod_eight {m : ℕ} (hm : m % 8 = 1 ∨ m % 8 = 7) : m ^ 2 % 16 = 1 := by
  have h : m % 16 = 1 ∨ m % 16 = 7 ∨ m % 16 = 9 ∨ m % 16 = 15 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h | h <;> simp [h]

theorem sq_mod_three {m : ℕ} (hm : ¬ 3 ∣ m) : m ^ 2 % 3 = 1 := by
  have h : ∀ r < 3, ¬ 3 ∣ r → r ^ 2 % 3 = 1 := by decide
  rw [Nat.pow_mod]
  exact h _ (Nat.mod_lt _ (by norm_num)) (fun h3 => hm ((Nat.dvd_mod_iff dvd_rfl).mp h3))

theorem sq_sub_one (q : ℕ) (hq : 1 ≤ q) : q ^ 2 - 1 = (q - 1) * (q + 1) := by
  zify [Nat.one_le_pow 2 q hq, hq]
  ring

theorem sq_sub_one' (q : ℕ) : q ^ 2 - 1 = (q - 1) * (q + 1) := by
  simpa [mul_comm] using Nat.sq_sub_sq q 1

theorem sq_sub_one_dvd_sixth (q : ℕ) : q ^ 2 - 1 ∣ q ^ 6 - 1 :=
  Nat.pow_sub_one_dvd_pow_sub_one q (by norm_num)

theorem sq_two_pow_mod_three (e : ℕ) : (2 ^ e) ^ 2 % 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, Nat.pow_mod]
  norm_num

theorem su3Order_factor {q : ℕ} (hq : 1 ≤ q) :
    (q ^ 2 - 1) * (q ^ 3 + 1) = (q - 1) * ((q + 1) ^ 2 * (q ^ 2 - q + 1)) := by
  have h2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  have h3 : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
  zify [hq, h2, h3]
  ring

theorem sub_one_dvd_pow_sub_pow_self {q : ℕ} (hq : 0 < q) (i k : ℕ) (hi : i ≤ k) :
    q - 1 ∣ q ^ k - q ^ i := by
  have h1 := Nat.sub_dvd_pow_sub_pow q 1 k
  have h2 := Nat.sub_dvd_pow_sub_pow q 1 i
  simp only [one_pow] at h1 h2
  have h3 := Nat.dvd_sub h1 h2
  have hle : q ^ i ≤ q ^ k := Nat.pow_le_pow_right hq hi
  have hpos : 1 ≤ q ^ i := Nat.one_le_pow _ _ hq
  have : q ^ k - 1 - (q ^ i - 1) = q ^ k - q ^ i := by omega
  rwa [this] at h3

theorem sub_one_le_pow (q k : ℕ) : q ^ k - 1 ≤ q ^ k := Nat.sub_le _ _

theorem succ_add_two_le_three_pow : ∀ t : ℕ, 1 ≤ t → t + 2 ≤ 3 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; omega

theorem succ_dvd_sq_sub_one {q : ℕ} (hq : 1 ≤ q) : q + 1 ∣ q ^ 2 - 1 :=
  ⟨q - 1, by zify [Nat.one_le_pow 2 q (by omega), hq]; ring⟩

theorem succ_le_pow_pred {p r : ℕ} (hp3 : 3 ≤ p) (hr : 2 ≤ r) : r + 1 ≤ p ^ (r - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
  have key : ∀ t : ℕ, t + 3 ≤ p ^ (t + 1) := by
    intro t
    induction t with
    | zero => simpa using hp3
    | succ t ih =>
      rw [pow_succ]
      nlinarith
  have e : t + 2 - 1 = t + 1 := by omega
  rw [e]
  exact key t

theorem succ_lt_two_pow {m : ℕ} (h : 2 ≤ m) : m + 1 < 2 ^ m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem survivor_numerics {n δ m c e : ℕ} (hδ : 1 ≤ δ) (hnδ : n ∣ δ) (hcm : c ≤ m)
    (hoff : 2 ^ (δ * m) ≤ e * 2 ^ (δ * c)) (hs : e * (2 ^ n) ^ c < (2 ^ n) ^ m) : False := by
  obtain ⟨r, rfl⟩ := hnδ
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; simp at hδ
    · exact h0
  have h1 : 2 ^ (n * r * m) = 2 ^ (n * r * (m - c)) * 2 ^ (n * r * c) := by
    rw [← pow_add]
    congr 1
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [h1] at hoff
  have h2 : 2 ^ (n * r * (m - c)) ≤ e :=
    Nat.le_of_mul_le_mul_right hoff (by positivity)
  have h3 : 2 ^ (n * (m - c)) ≤ 2 ^ (n * r * (m - c)) := by
    apply Nat.pow_le_pow_right (by norm_num)
    calc n * (m - c) = n * 1 * (m - c) := by ring
      _ ≤ n * r * (m - c) := by gcongr
  have h4 : (2 ^ n) ^ m = 2 ^ (n * (m - c)) * (2 ^ n) ^ c := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [h4] at hs
  have h5 : 2 ^ (n * (m - c)) * (2 ^ n) ^ c ≤ e * (2 ^ n) ^ c :=
    Nat.mul_le_mul_right _ (h3.trans h2)
  omega

theorem suz_field_two_pow {n m : ℕ} (h : 2 ^ n - 1 ∣ 2 ^ m - 1) : n ∣ m := by
  have h1 : Nat.gcd (2 ^ n - 1) (2 ^ m - 1) = 2 ^ n - 1 := Nat.gcd_eq_left h
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at h1
  have h2 : 2 ^ Nat.gcd n m = 2 ^ n := by
    have := Nat.one_le_two_pow (n := Nat.gcd n m)
    have := Nat.one_le_two_pow (n := n)
    omega
  exact Nat.gcd_eq_left_iff_dvd.1 (Nat.pow_right_injective (le_refl 2) h2)

theorem suzuki_twist_order_square (a : ℕ) : (2 ^ (a + 1)) ^ 2 = 2 * 2 ^ (2 * a + 1) := by
  rw [← pow_mul, show (a + 1) * 2 = (2 * a + 1) + 1 by ring, pow_succ]
  ring

theorem sy_hn : (11200 : ℕ) < 2 ^ 32 := by norm_num

theorem szTorus_coprime (a : ℕ) : Nat.Coprime (2 ^ (a + 1) + 1) (2 ^ (2 * a + 1) - 1) := by
  have hX : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have hY : 1 ≤ 2 ^ (2 * a + 1) := Nat.one_le_two_pow
  have key : (2 ^ (a + 1) + 1) * (2 ^ (a + 1) - 1) = 2 * (2 ^ (2 * a + 1) - 1) + 1 := by
    have h3 : (2 : ℤ) ^ (a + 1) * 2 ^ (a + 1) = 2 * 2 ^ (2 * a + 1) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      ring
    zify [hX, hY]
    linear_combination h3
  show Nat.gcd _ _ = 1
  have hg1 := Nat.gcd_dvd_left (2 ^ (a + 1) + 1) (2 ^ (2 * a + 1) - 1)
  have hg2 := Nat.gcd_dvd_right (2 ^ (a + 1) + 1) (2 ^ (2 * a + 1) - 1)
  have h4 : Nat.gcd (2 ^ (a + 1) + 1) (2 ^ (2 * a + 1) - 1) ∣ 2 * (2 ^ (2 * a + 1) - 1) + 1 :=
    key ▸ dvd_mul_of_dvd_left hg1 _
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_of_dvd_right hg2 2)).mp h4)

theorem testBit_ent (X b w r : Nat) :
    (X / 2 ^ b % 2 ^ w).testBit r = (decide (r < w) && X.testBit (r + b)) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]

theorem testBit_field (w P i b : Nat) :
    (P / 2 ^ (w * i) % 2 ^ w).testBit b = (decide (b < w) && P.testBit (w * i + b)) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm b]

theorem testBit_fld (X o w t : ℕ) :
    (Nat.land (Nat.shiftRight X o) (2 ^ w - 1)).testBit t =
      (decide (t < w) && X.testBit (o + t)) := by
  change ((X >>> o) &&& (2 ^ w - 1)).testBit t = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.and_comm]

theorem testBit_ge {n c q : Nat} (hc : c < 2 ^ n) (hq : n ≤ q) : Nat.testBit c q = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hq))

theorem testBit_of_range {p k : ℕ} (h1 : 2 ^ k ≤ p) (h2 : p < 2 ^ (k + 1)) :
    p.testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h : p / 2 ^ k = 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [one_mul]
      exact h1
    · rw [pow_succ] at h2
      linarith
  simp [h]

theorem testBit_spread {d : Nat} (hd : 0 < d) {y : Nat} (hy : y < 2 ^ d) (k : Nat) (hk : k < d) :
    ∀ (b S : Nat), (∀ i, S.testBit i = true → d ∣ i) →
      (S * y).testBit (d * b + k) = (S.testBit (d * b) && y.testBit k) := by
  have hS0 : ∀ S : Nat, (∀ i, S.testBit i = true → d ∣ i) → S % 2 ^ d < 2 := by
    intro S hS
    have := Nat.lt_pow_two_of_testBit (S % 2 ^ d) (n := 1) (fun i hi => by
      rw [Nat.testBit_mod_two_pow]
      by_cases hid : i < d
      · have : ¬ S.testBit i = true := fun h => by
          obtain ⟨q, hq⟩ := hS i h
          rcases q with _ | q
          · omega
          · have : d ≤ i := by rw [hq]; exact Nat.le_mul_of_pos_right _ (by omega)
            omega
        simp [hid, this]
      · simp [hid])
    simpa using this
  intro b
  induction b with
  | zero =>
    intro S hS
    have h0 := hS0 S hS
    have e : S * y = 2 ^ d * (S / 2 ^ d * y) + S % 2 ^ d * y := by
      conv_lhs => rw [← Nat.div_add_mod S (2 ^ d)]
      ring
    have hlt : S % 2 ^ d * y < 2 ^ d := by
      rcases (by omega : S % 2 ^ d = 0 ∨ S % 2 ^ d = 1) with h | h <;> rw [h] <;> omega
    rw [Nat.mul_zero, Nat.zero_add, e, Nat.testBit_two_pow_mul_add _ hlt, ite_eq_left hk]
    have h0' : S.testBit 0 = decide (S % 2 ^ d = 1) := by
      have : S.testBit 0 = (S % 2 ^ d).testBit 0 := by
        rw [Nat.testBit_mod_two_pow]
        simp [hd]
      rw [this]
      rcases (by omega : S % 2 ^ d = 0 ∨ S % 2 ^ d = 1) with h | h <;> rw [h] <;> rfl
    rw [h0']
    rcases (by omega : S % 2 ^ d = 0 ∨ S % 2 ^ d = 1) with h | h <;> rw [h] <;> simp
  | succ b ih =>
    intro S hS
    have e : S * y = 2 ^ d * (S / 2 ^ d * y) + S % 2 ^ d * y := by
      conv_lhs => rw [← Nat.div_add_mod S (2 ^ d)]
      ring
    have h0 := hS0 S hS
    have hlt : S % 2 ^ d * y < 2 ^ d := by
      rcases (by omega : S % 2 ^ d = 0 ∨ S % 2 ^ d = 1) with h | h <;> rw [h] <;> omega
    have hS' : ∀ i, (S / 2 ^ d).testBit i = true → d ∣ i := by
      intro i hi
      rw [Nat.testBit_div_two_pow] at hi
      have := hS _ hi
      exact (Nat.dvd_add_right (dvd_refl d)).1 (by rw [Nat.add_comm]; exact this)
    have h1 : ¬ d * (b + 1) + k < d := by
      have := Nat.le_mul_of_pos_right d (by omega : 0 < b + 1)
      omega
    have e1 : d * (b + 1) + k - d = d * b + k := by rw [Nat.mul_succ]; omega
    rw [e, Nat.testBit_two_pow_mul_add _ hlt, ite_eq_right h1, e1, ih _ hS']
    rw [Nat.testBit_div_two_pow]
    rfl

theorem testBit_sub_pow {G g : ℕ} (h : G.testBit g = true) (j : ℕ) :
    (G - 2 ^ g).testBit j = (G.testBit j && !decide (j = g)) := by
  have hq : (G / 2 ^ g) % 2 = 1 := by
    have := Nat.testBit_div_two_pow (n := g) G 0
    rw [Nat.zero_add, h, Nat.testBit_zero] at this
    simpa using this
  have hr : G % 2 ^ g < 2 ^ g := Nat.mod_lt _ (by positivity)
  have e1 : G = 2 ^ g * (G / 2 ^ g) + G % 2 ^ g := (Nat.div_add_mod G _).symm
  have hx : 1 ≤ G / 2 ^ g := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hq; simp at hq
  have e2 : G - 2 ^ g = 2 ^ g * (G / 2 ^ g - 1) + G % 2 ^ g := by
    rw [Nat.mul_sub_one]
    have : 2 ^ g ≤ 2 ^ g * (G / 2 ^ g) := Nat.le_mul_of_pos_right _ hx
    omega
  rw [e2, Nat.testBit_two_pow_mul_add _ hr]
  conv_rhs => rw [e1, Nat.testBit_two_pow_mul_add _ hr]
  by_cases hj : j < g
  · simp [hj, show j ≠ g by omega]
  · simp only [hj, ite_false]
    by_cases hjg : j = g
    · subst hjg
      simp only [Nat.sub_self, Nat.testBit_zero, decide_true, Bool.not_true, Bool.and_false]
      have : (G / 2 ^ j - 1) % 2 = 0 := by omega
      simp [this]
    · simp only [hjg, decide_false, Bool.not_false, Bool.and_true]
      obtain ⟨k, hk⟩ : ∃ k, j - g = k + 1 := ⟨j - g - 1, by omega⟩
      rw [hk, ← Nat.testBit_div_two, ← Nat.testBit_div_two]
      congr 1
      omega

theorem three_dvd_card_mul (m : ℕ) : 3 ∣ 2 ^ m * ((2 ^ m) ^ 2 - 1) := by
  refine Dvd.dvd.mul_left ?_ _
  have h := Nat.sub_dvd_pow_sub_pow 4 1 m
  rw [one_pow] at h
  rw [← pow_mul, mul_comm, pow_mul]
  exact h

theorem three_dvd_four_pow_sub_one (a : ℕ) : 3 ∣ 4 ^ a - 1 := by
  simpa using Nat.sub_dvd_pow_sub_pow 4 1 a

theorem three_dvd_mul_sq_sub_one (n : ℕ) : 3 ∣ n * (n ^ 2 - 1) := by
  rcases n with _ | m
  · simp
  · have h : (m + 1) ^ 2 - 1 = m * (m + 2) :=
      Nat.sub_eq_of_eq_add (by ring)
    rw [h]
    have h3 : 3 ∣ m ∨ 3 ∣ m + 1 ∨ 3 ∣ m + 2 := by omega
    rcases h3 with h3 | h3 | h3
    · exact ((h3.mul_right _).mul_left _)
    · exact h3.mul_right _
    · exact ((h3.mul_left _).mul_left _)

theorem three_dvd_mul_sq_sub_one' {q : ℕ} (hq : 1 ≤ q) : 3 ∣ q * (q ^ 2 - 1) := by
  have h : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring_nf
    omega
  rw [h]
  have hr := Nat.mod_lt q (show 3 > 0 by norm_num)
  interval_cases hq3 : q % 3
  · exact Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero hq3) _
  · exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _
  · exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero (by omega)) _) _

theorem three_dvd_of_card {N q : ℕ} (h : N * 2 = q * (q ^ 2 - 1)) : 3 ∣ N := by
  have hq1 : 1 ≤ q ∨ q = 0 := by omega
  rcases hq1 with hq1 | rfl
  · have hQ : q * (q ^ 2 - 1) + q = q ^ 3 := by
      have h2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq1
      zify [h2]
      ring
    have hmod : q ^ 3 % 3 = (q % 3) ^ 3 % 3 := Nat.pow_mod q 3 3
    have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases h3 with h' | h' | h' <;> rw [h'] at hmod <;> norm_num at hmod <;> omega
  · simp at h
    omega

theorem three_dvd_of_five_dvd {n : ℕ} (h : 5 ∣ 2 ^ n - 1) : 3 ∣ 2 ^ n - 1 := by
  obtain ⟨g, hg⟩ : ∃ g, Nat.gcd n 4 = g := ⟨_, rfl⟩
  have h5 : 5 ∣ 2 ^ g - 1 := by
    rw [← hg, ← Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd h (by norm_num)
  have hg4 : g ∣ 4 := hg ▸ Nat.gcd_dvd_right n 4
  have h4 : g = 4 := by
    have hle : g ≤ 4 := Nat.le_of_dvd (by norm_num) hg4
    interval_cases g <;> simp_all
  have h2 : Nat.gcd n 2 = 2 :=
    Nat.gcd_eq_right ((show 2 ∣ 4 by norm_num).trans (h4 ▸ hg ▸ Nat.gcd_dvd_left n 4))
  have h3 := Nat.gcd_dvd_left (2 ^ n - 1) (2 ^ 2 - 1)
  rw [Nat.pow_sub_one_gcd_pow_sub_one, h2] at h3
  norm_num at h3
  exact h3

theorem three_dvd_sq_sub_one (n : ℕ) : 3 ∣ (2 ^ n) ^ 2 - 1 := by
  have h := Nat.sub_one_dvd_pow_sub_one 4 n
  rw [← pow_mul, mul_comm, pow_mul]
  exact h

theorem three_dvd_two_pow_add_one_of_mul {d : ℕ} (h : 3 ∣ 2 ^ (3 * d) + 1) : 3 ∣ 2 ^ d + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero] at h ⊢
  rw [pow_mul', Nat.add_mod, Nat.pow_mod] at h
  have hr := Nat.mod_lt (2 ^ d) (show 3 > 0 by norm_num)
  interval_cases hm : 2 ^ d % 3
  · simp at h
  · simp at h
  · omega

theorem three_dvd_two_pow_add_one_of_odd {n : ℕ} (hodd : n % 2 = 1) : 3 ∣ 2 ^ n + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_succ, pow_mul]
  norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]

theorem three_dvd_two_pow_odd_add_one (a : ℕ) : 3 ∣ 2 ^ (2 * a + 1) + 1 := by
  simpa using Odd.nat_add_dvd_pow_add_pow 2 1 (odd_two_mul_add_one a)

theorem three_dvd_two_pow_two_mul_sub_one (n : ℕ) : 3 ∣ 2 ^ (2 * n) - 1 := by
  rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  simpa using Nat.sub_one_dvd_pow_sub_one 4 n

theorem three_le_of_dvd {p f : ℕ} (hp5 : 5 ≤ p) (hf : 1 ≤ f)
    (hpf : p ∣ 2 ^ f - 1) : 3 ≤ f := by
  by_contra hf3
  interval_cases f
  · have := Nat.le_of_dvd (by norm_num) hpf
    norm_num at this
    omega
  · have := Nat.le_of_dvd (by norm_num) hpf
    norm_num at this
    omega

theorem three_mul_le_three_pow : ∀ a : ℕ, 3 * a ≤ 3 ^ a
  | 0 => by norm_num
  | a + 1 => by
    have h := three_mul_le_three_pow a
    have h1 : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

theorem three_pair_ne {f : ℕ} (hf : 2 ≤ f) : ((3 : ℕ), 2 ^ f) ≠ (3, 2) := by
  intro h
  have h2 : 2 ^ f = 2 ^ 1 := congrArg Prod.snd h
  have := Nat.pow_right_injective (le_refl 2) h2
  omega

theorem three_pow_ge (m : ℕ) : 2 * m + 1 ≤ 3 ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem three_pow_mod_eight (k : ℕ) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ]
    omega

theorem three_pow_odd_mod_eight (a : ℕ) : 3 ^ (2 * a + 1) % 8 = 3 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem three_pow_odd_mod_five (m : ℕ) : 3 ^ (2 * m + 1) % 5 = 2 ∨ 3 ^ (2 * m + 1) % 5 = 3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, pow_add, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

theorem twentySeven_dvd_sl {q : ℕ} (hq : q % 3 = 1) :
    27 ∣ q ^ 3 * (q ^ 2 - 1) * (q ^ 3 - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 1 := ⟨q / 3, by omega⟩
  have h1 : (3 * k + 1) ^ 2 - 1 = 3 * k * (3 * k + 2) :=
    Nat.sub_eq_of_eq_add (by ring)
  have h2 : (3 * k + 1) ^ 3 - 1 = 9 * k * (3 * k ^ 2 + 3 * k + 1) :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [h1, h2]
  exact ⟨(3 * k + 1) ^ 3 * (k * (3 * k + 2)) * (k * (3 * k ^ 2 + 3 * k + 1)), by ring⟩

theorem twentySeven_dvd_su {q : ℕ} (hq : q % 3 = 2) :
    27 ∣ q ^ 3 * (q ^ 2 - 1) * (q ^ 3 + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by omega⟩
  have h1 : (3 * k + 2) ^ 2 - 1 = 3 * (k + 1) * (3 * k + 1) :=
    Nat.sub_eq_of_eq_add (by ring)
  have h2 : (3 * k + 2) ^ 3 + 1 = 9 * (3 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1) := by ring
  rw [h1, h2]
  exact ⟨(3 * k + 2) ^ 3 * ((k + 1) * (3 * k + 1)) * (3 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1),
    by ring⟩

theorem two_dvd_cubeSub (x : ℕ) : 2 ∣ x * (x ^ 2 - 1) := by
  rcases Nat.even_or_odd x with h | h
  · exact Dvd.dvd.mul_right (even_iff_two_dvd.mp h) _
  · exact Dvd.dvd.mul_left (even_iff_two_dvd.mp (Nat.Odd.sub_odd h.pow odd_one)) _

theorem two_dvd_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)

theorem two_le_of_dvd_five {f : ℕ} (h5 : 5 ∣ 2 ^ f + 1) : 2 ≤ f := by
  by_contra h
  have : f = 0 ∨ f = 1 := by omega
  rcases this with rfl | rfl <;> norm_num at h5

theorem two_le_of_four_le_pow {f : ℕ} (h : 4 ≤ 2 ^ f) : 2 ≤ f := by
  by_contra hf
  have : f ≤ 1 := by omega
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
  omega

theorem two_le_of_three_le_two_pow {f : ℕ} (h : 3 ≤ 2 ^ f) : 2 ≤ f := by
  by_contra hf
  push Not at hf
  interval_cases f <;> norm_num at h

theorem two_le_pow {n : ℕ} (hn : 3 ≤ n) : 2 ≤ 2 ^ (n - 2) :=
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem two_le_two_pow {e : ℕ} (he : 1 ≤ e) : 2 ≤ 2 ^ e := Nat.one_lt_two_pow (by omega)

theorem two_le_two_pow_odd (a : ℕ) : 2 ≤ 2 ^ (2 * a + 1) :=
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ (2 * a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem two_lt_eight : 2 < 2 ^ 3 := by norm_num

theorem two_mul_add_one_le_pow {p : ℕ} (hp : 3 ≤ p) (a : ℕ) : 2 * a + 1 ≤ p ^ a := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith

theorem two_mul_add_two_le_two_pow {b : ℕ} (hb : 3 ≤ b) : 2 * b + 2 ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem two_mul_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  have h1 : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

theorem two_mul_lt_two_pow {f : ℕ} (hf : 3 ≤ f) : 2 * f < 2 ^ f := by
  induction f, hf using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega

theorem two_mul_pow_add_two_lt {q k m : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hkm : k + 2 ≤ m) :
    2 * q ^ k + 2 < q ^ m := by
  have h1 : q ^ k * q ^ 2 ≤ q ^ m := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) hkm
  have h2 : 4 ≤ q ^ 2 := by nlinarith
  have h3 : 2 ≤ q ^ k := le_trans hq (Nat.le_self_pow (by omega) q)
  nlinarith

theorem two_pow_card_ne_168 {n : ℕ} (hn : 2 ≤ n) : 2 ^ n * ((2 ^ n) ^ 2 - 1) ≠ 168 := by
  intro h
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · obtain rfl : n = 2 := by omega
    norm_num at h
  · have h8 : 8 ≤ 2 ^ n := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
    have h64 : 64 ≤ (2 ^ n) ^ 2 := by nlinarith
    have : 8 * 63 ≤ 2 ^ n * ((2 ^ n) ^ 2 - 1) := Nat.mul_le_mul h8 (by omega)
    omega

theorem two_pow_double_sub_one (a : ℕ) : 2 ^ (2 * a) - 1 = (2 ^ a - 1) * (2 ^ a + 1) := by
  have h := Nat.mul_self_sub_mul_self_eq (2 ^ a) 1
  rw [one_mul, ← pow_add, ← two_mul] at h
  rw [h, mul_comm]

theorem two_pow_dvd_of_dvd_two_mul {n m : ℕ} (h : 2 ^ (n + 1) ∣ 2 * m) :
    2 ^ n ∣ m := by
  rw [pow_succ, mul_comm] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h

theorem two_pow_eight_mul (k : ℕ) : 2 ^ (8 * k) = 256 ^ k := by
  rw [pow_mul]
  norm_num

theorem two_pow_eq_four {f : ℕ} (h : 2 ^ f = 4) : f = 2 :=
  Nat.pow_right_injective (le_refl 2) (by simpa using h)

theorem two_pow_ge_133 {t : ℕ} (h : 12 ≤ t) : 133 * t + 1 ≤ 2 ^ t := by
  induction t, h using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; omega

theorem two_pow_gt_four {m : ℕ} (h : 4 ≤ m) : 2 * m + 2 < 2 ^ m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem two_pow_gt_two_mul (m : ℕ) (hm : 3 ≤ m) : 2 * m < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

theorem two_pow_inj {a b : ℕ} (h : 2 ^ a = 2 ^ b) : a = b :=
  Nat.pow_right_injective le_rfl h

theorem two_pow_le_eight {n : ℕ} (h : 2 ^ n ∣ 168) : 2 ^ n ≤ 8 := by
  by_contra hc
  push Not at hc
  have h4 : 4 ≤ n := by
    by_contra h'
    push Not at h'
    interval_cases n <;> simp_all
  have : 2 ^ 4 ∣ 168 := (Nat.pow_dvd_pow 2 h4).trans h
  norm_num at this

theorem two_pow_lt (i : Fin 6) : 2 ^ i.val < 64 := by
  have := Nat.pow_lt_pow_right (a := 2) (by norm_num) i.isLt
  simpa using this

theorem two_pow_lt_32 : ∀ t : Fin 5, 2 ^ (t : ℕ) < 32 := by decide

theorem two_pow_lt_512 {m : ℕ} (hm : m < 9) : 2 ^ m < 512 := by
  interval_cases m <;> norm_num

theorem two_pow_mod_five (a : ℕ) : 2 ^ a % 5 = 2 ^ (a % 4) % 5 := by
  conv_lhs => rw [← Nat.div_add_mod a 4, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem two_pow_mod_nine (p : ℕ) : 2 ^ p % 9 = 2 ^ (p % 6) % 9 := by
  conv_lhs => rw [← Nat.div_add_mod p 6, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem two_pow_mod_nine_of_odd {n : ℕ} (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 5 := by
  have h6 : 2 ^ n % 9 = 2 ^ (n % 6) % 9 := by
    conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rw [h6]
  interval_cases hn : n % 6 <;> simp <;> omega

theorem two_pow_mod_nine_of_three_dvd {m : ℕ} (hm : 3 ∣ m) : 2 ^ m % 9 = 1 ∨ 2 ^ m % 9 = 8 := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_mul]
  norm_num
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

theorem two_pow_mod_of_two_pow_eleven {p : ℕ} (hp : 2 ^ 11 % p = 1) (m : ℕ) :
    2 ^ m % p = 2 ^ (m % 11) % p := by
  conv_lhs => rw [← Nat.div_add_mod m 11, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, hp, one_pow, Nat.one_mod_eq_one.mpr (by
    rintro rfl; simp at hp), one_mul, Nat.mod_mod]

theorem two_pow_mod_seven (g : ℕ) : 2 ^ g % 7 = 1 ∨ 2 ^ g % 7 = 2 ∨ 2 ^ g % 7 = 4 := by
  induction g with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem two_pow_mod_three (m : ℕ) : 2 ^ m % 3 = 1 ∨ 2 ^ m % 3 = 2 := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem two_pow_mod_three_ne_zero (n : ℕ) : 2 ^ n % 3 ≠ 0 := by
  intro h
  have h3 : 3 ∣ 2 ^ n := Nat.dvd_of_mod_eq_zero h
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
    (Nat.prime_three.dvd_of_dvd_pow h3)
  omega

theorem two_pow_mod_three_of_even_chev2 {f : ℕ} (h : f % 2 = 0) : 2 ^ f % 3 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, f = 2 * m := ⟨f / 2, by omega⟩
  rw [pow_mul, Nat.pow_mod]
  norm_num

theorem two_pow_mod_three_of_odd_chev2 {t : ℕ} (ht : t % 2 = 1) : 2 ^ t % 3 = 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, t = 2 * r + 1 := ⟨t / 2, by omega⟩
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem two_pow_mul_lt {f a k r : ℕ} (hr : r < (2 ^ f) ^ k) :
    2 ^ (f * a) * r < 2 ^ (f * (a + k)) :=
  calc 2 ^ (f * a) * r < 2 ^ (f * a) * (2 ^ f) ^ k :=
        Nat.mul_lt_mul_of_pos_left hr (by positivity)
    _ = 2 ^ (f * (a + k)) := by ring

theorem two_pow_mul_ne_120 (n : ℕ) : 2 ^ n * (4 ^ n - 1) ≠ 120 := by
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num
  · have h8 : 8 ≤ 2 ^ n := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
    have h64 : 64 ≤ 4 ^ n := by
      calc 64 = 4 ^ 3 := by norm_num
        _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) h
    have : 63 ≤ 4 ^ n - 1 := by omega
    nlinarith

theorem two_pow_mul_ne_20160 (n : ℕ) : 2 ^ n * (4 ^ n - 1) ≠ 20160 := by
  by_cases hn : n ≤ 4
  · interval_cases n <;> norm_num
  · push Not at hn
    have h1 : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h2 : 4 ^ 5 ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h3 : 32 * 1023 ≤ 2 ^ n * (4 ^ n - 1) := Nat.mul_le_mul (by simpa using h1) (by omega)
    omega

theorem two_pow_ne_of_two_le {n : ℕ} (hn : 2 ≤ n) : 2 ^ n ≠ 2 ∧ 2 ^ n ≠ 3 := by
  have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

theorem two_pow_odd_mod_three (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem two_pow_pow (e a : ℕ) : (2 ^ e) ^ a = 2 ^ (a * e) := by
  rw [← pow_mul, mul_comm]

theorem two_pow_sq (n : ℕ) : (2 ^ n) ^ 2 = 4 ^ n := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem two_pow_sq_mod_three (k : ℕ) : (2 ^ k * 2 ^ k) % 3 = 1 := by
  rw [← mul_pow]
  norm_num [Nat.pow_mod]

theorem two_pow_sub_one_dvd (f k : ℕ) : 2 ^ f - 1 ∣ 2 ^ (k * f) - 1 := by
  have := Nat.sub_dvd_pow_sub_pow (2 ^ f) 1 k
  rwa [one_pow, ← pow_mul'] at this

theorem two_pow_sub_one_inj {a b : ℕ} (h : 2 ^ a - 1 = 2 ^ b - 1) : a = b := by
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  exact Nat.pow_right_injective (le_refl 2) (show 2 ^ a = 2 ^ b by omega)

theorem two_pow_sub_one_odd {f : ℕ} (hf : 1 ≤ f) : ¬ 2 ∣ 2 ^ f - 1 := by
  have h1 : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
  have h2 : 0 < 2 ^ f := by positivity
  omega

theorem two_pow_two_mul_add_one_mod_five (m : ℕ) : 2 ^ (2 * m + 1) % 5 = 2 ∨ 2 ^ (2 * m + 1) % 5 = 3 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
    omega

theorem two_pow_two_mul_mod_three (m : ℕ) : 2 ^ (2 * m) % 3 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

theorem uc22p218c_ne_two_of_dvd {g p : ℕ} (hg : 1 ≤ g) (h : p ∣ 2 ^ g - 1) : p ≠ 2 := by
  rintro rfl
  have h2 : 2 ∣ 2 ^ g := dvd_pow_self 2 (by omega)
  have h3 : 0 < 2 ^ g := Nat.two_pow_pos g
  omega

theorem uni_three_dvd_of_cube {x : ℕ} (h : 3 ∣ x ^ 3 + 1) : 3 ∣ x + 1 := by
  have h1 := Nat.pow_mod x 3 3
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h2 | h2 | h2 <;>
    simp [h2] at h1 <;> omega

theorem wk6_testBit_hi {T : ℕ} (hT : T < 2 ^ 16) {i : ℕ} (hi : 16 ≤ i) : T.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hT (Nat.pow_le_pow_right (by norm_num) hi))

theorem xorLoop_lt (g : ℕ → ℕ) {S : ℕ} (hg : ∀ i, g i < 2 ^ S) : ∀ n,
    Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.xor acc (g i)) n < 2 ^ S
  | 0 => Nat.two_pow_pos S
  | n + 1 => Nat.xor_lt_two_pow (xorLoop_lt g hg n) (hg n)

theorem xor_clear {x i : ℕ} (hx : x.testBit i = false) : x ^^^ 2 ^ i = x + 2 ^ i := by
  have h0 : x / 2 ^ i % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hx
    simp only [decide_eq_false_iff_not] at hx
    omega
  have hl : x % 2 ^ (i + 1) < 2 ^ i := by
    rw [Nat.mod_pow_succ, h0, Nat.mul_zero, Nat.add_zero]
    exact Nat.mod_lt _ (Nat.two_pow_pos i)
  have hx' : x = 2 ^ (i + 1) * (x / 2 ^ (i + 1)) + x % 2 ^ (i + 1) := (Nat.div_add_mod x _).symm
  generalize x / 2 ^ (i + 1) = h at hx'
  generalize x % 2 ^ (i + 1) = l at hx' hl
  subst hx'
  have hp : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ, Nat.mul_comm]
  have hl1 : l < 2 ^ (i + 1) := by omega
  have hl2 : l + 2 ^ i < 2 ^ (i + 1) := by omega
  rw [Nat.add_assoc]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hl1, Nat.testBit_two_pow_mul_add _ hl2,
    ← Nat.or_two_pow_eq_add_of_lt hl, Nat.testBit_two_pow]
  split_ifs with hj
  · rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hij : i = j
    · subst hij
      simp [Nat.testBit_lt_two_pow hl]
    · simp [hij]
  · have hij : i ≠ j := by omega
    simp [hij]

theorem xor_lt_of_pivot {k a b : ℕ} (ha : 2 ^ k ≤ a) (ha' : a < 2 ^ (k + 1)) (hb : 2 ^ k ≤ b)
    (hb' : b < 2 ^ (k + 1)) : a ^^^ b < 2 ^ k := by
  have hbit : ∀ x, 2 ^ k ≤ x → x < 2 ^ (k + 1) → x.testBit k = true := fun x h1 h2 => by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by rw [pow_succ] at h2; omega)]
    rfl
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_xor]
  rcases Nat.eq_or_lt_of_le hi with rfl | hlt
  · rw [hbit a ha ha', hbit b hb hb']
    rfl
  · have h1 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hlt
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha' h1),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb' h1)]
    rfl

theorem xor_powC {z n : Nat} (hz : z < 2 ^ n) : z ^^^ 2 ^ n = 2 ^ n + z := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy i n with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h, decide_eq_false (by omega), Bool.xor_false]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz]
    simp
  · have h1 : z < 2 ^ i := lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) h.le)
    have h2 : 2 ^ n + z < 2 ^ i := by
      have : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      rw [Nat.pow_succ] at this
      omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2, decide_eq_false (by omega)]
    rfl

theorem xor_split (i a b a' b' : ℕ) (hb : b < 2 ^ i) (hb' : b' < 2 ^ i) :
    (2 ^ i * a + b) ^^^ (2 ^ i * a' + b') = 2 ^ i * (a ^^^ a') + (b ^^^ b') := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hb',
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hb hb'), Nat.testBit_xor, Nat.testBit_xor]
  split_ifs <;> rfl

theorem xor_two_pow_of_lt {w j : ℕ} (h : w < 2 ^ j) : w ^^^ 2 ^ j = w + 2 ^ j := by
  rw [← Nat.or_two_pow_eq_add_of_lt h]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hij : j = i
  · subst hij
    rw [Nat.testBit_lt_two_pow h]
    simp
  · simp [hij]

section

theorem A_gt_B {a : ℕ} (ha : 2 ≤ a) :
    a ^ 3 * ((a ^ 2 - 1) * (a ^ 3 - 1)) < a ^ 3 * ((a ^ 2 - 1) * (a ^ 3 + 1)) := by
  have h0 : 0 < a ^ 3 := pow_pos (by omega) 3
  have h4 : 4 ≤ a ^ 2 := by nlinarith
  have hpos : 0 < a ^ 2 - 1 := by omega
  have h3 : a ^ 3 - 1 < a ^ 3 + 1 := by omega
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h3 hpos) h0

theorem A_lt_B_succ {a : ℕ} (ha : 2 ≤ a) :
    a ^ 3 * ((a ^ 2 - 1) * (a ^ 3 + 1)) <
      (a + 1) ^ 3 * (((a + 1) ^ 2 - 1) * ((a + 1) ^ 3 - 1)) := by
  have h0 : 0 < a ^ 3 := pow_pos (by omega) 3
  have h4 : 4 ≤ a ^ 2 := by nlinarith
  have hpos : 0 < a ^ 2 - 1 := by omega
  have e3 : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by ring
  have e2 : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
  have hA : a ^ 3 ≤ (a + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hB : a ^ 2 - 1 ≤ (a + 1) ^ 2 - 1 := by omega
  have hC : a ^ 3 + 1 < (a + 1) ^ 3 - 1 := by omega
  have h5 : (a ^ 2 - 1) * (a ^ 3 + 1) < (a ^ 2 - 1) * ((a + 1) ^ 3 - 1) :=
    mul_lt_mul_of_pos_left hC hpos
  have h6 : (a ^ 2 - 1) * ((a + 1) ^ 3 - 1) ≤ ((a + 1) ^ 2 - 1) * ((a + 1) ^ 3 - 1) :=
    Nat.mul_le_mul_right _ hB
  have h7 : a ^ 3 * ((a ^ 2 - 1) * (a ^ 3 + 1)) <
      a ^ 3 * (((a + 1) ^ 2 - 1) * ((a + 1) ^ 3 - 1)) :=
    mul_lt_mul_of_pos_left (lt_of_lt_of_le h5 h6) h0
  exact lt_of_lt_of_le h7 (Nat.mul_le_mul_right _ hA)

theorem N_plus_le_N_minus (Q : ℕ) :
    Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 - 1)) ≤ Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 + 1)) :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem add_two_pow_mul_lt {a c m n : ℕ} (ha : a < 2 ^ m) (hc : c < 2 ^ n) :
    a + 2 ^ m * c < 2 ^ (m + n) := by
  calc a + 2 ^ m * c < 2 ^ m + 2 ^ m * c := Nat.add_lt_add_right ha _
    _ = 2 ^ m * (c + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_left _ hc
    _ = 2 ^ (m + n) := (Nat.pow_add 2 m n).symm

theorem arith_three {a c i : ℕ} (h7 : a * 7 = 2 ^ c * 168) (h3 : 3 * i = a) : ¬ 3 ∣ i := by
  have hi : i = 2 ^ c * 8 := by
    generalize 2 ^ c = t at h7
    omega
  rw [hi]
  intro hd
  rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with hd | hd
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
    omega
  · omega

theorem bmSTS_powTwo_mul (i : ℕ) : 2 ^ i * 2 ^ i = 2 ^ (2 * i) := by
  rw [← pow_add, two_mul]

theorem boolNat_lt (b : Bool) : Bool.rec (motive := fun _ => ℕ) 0 1 b < 2 ^ 1 := by
  cases b <;> decide

theorem bound_T
    {Q : ℕ} (hQ : 19 ≤ Q) :
    1100000000 ≤ Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 + 1)) / 3 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h1 : 6859 ≤ Q ^ 3 := by
    calc 6859 = 19 ^ 3 := by norm_num
      _ ≤ Q ^ 3 := Nat.pow_le_pow_left hQ 3
  have h2 : 360 ≤ Q ^ 2 - 1 := by
    have : 361 ≤ Q ^ 2 := by
      calc 361 = 19 ^ 2 := by norm_num
        _ ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
    omega
  have h3 : 6860 ≤ Q ^ 3 + 1 := by omega
  calc 1100000000 * 3 ≤ 6859 * (360 * 6860) := by norm_num
    _ ≤ Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 + 1)) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)

theorem byte_add_high {W B i n : ℕ} (hi : i < n) :
    (W + B * 256 ^ n) / 256 ^ i % 256 = W / 256 ^ i % 256 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have e : B * 256 ^ (i + d + 1) = 256 ^ i * (256 * (B * 256 ^ d)) := by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

lemma cbK_lt72 {c k : ℕ} (hc : c < 2 ^ 72) (h : c.testBit k = true) : k < 72 := by
  by_contra hk
  have hk' : 72 ≤ k := by omega
  have h1 : 2 ^ k ≤ c := Nat.ge_two_pow_of_testBit h
  have h2 : 2 ^ 72 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk'
  omega

theorem cenV_div_add {x k i : Nat} (hi : i < k) :
    (x + 2 ^ k) / 2 ^ i % 2 = x / 2 ^ i % 2 := by
  have h2 : (2 : Nat) ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1
    omega
  rw [h2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]

theorem cenV_div_add_self {x k : Nat} (hx : x < 2 ^ k) :
    (x + 2 ^ k) / 2 ^ k % 2 = 1 := by
  rw [show x + 2 ^ k = x + 2 ^ k * 1 by rw [Nat.mul_one],
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem cube_add_one_factor {q : ℕ} (hq : 1 ≤ q) : q ^ 3 + 1 = (q + 1) * (q ^ 2 - q + 1) := by
  have h2 : q ≤ q ^ 2 := by nlinarith
  zify [h2]
  ring

theorem cube_mod_nine (c : ℕ) : c ^ 3 % 9 = 0 ∨ c ^ 3 % 9 = 1 ∨ c ^ 3 % 9 = 8 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt c (show 0 < 9 by norm_num)
  interval_cases (c % 9) <;> simp

theorem cv_flip_bit (c j i : Nat) : (c ^^^ 2 ^ j).testBit i = (c.testBit i ^^ decide (j = i)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]

theorem dig_concat {B A v k i : ℕ} (hB : 0 < B) (hA : A < B ^ k) :
    (A + v * B ^ k) / B ^ i % B = if i < k then A / B ^ i % B else v / B ^ (i - k) % B := by
  split_ifs with hi
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hi
    have e : v * B ^ (i + t + 1) = B ^ i * (B * (v * B ^ t)) := by ring
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    have e : (A + v * B ^ k) / B ^ (k + j) = v / B ^ j := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm v, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt hA, Nat.zero_add]
    rw [e, Nat.add_sub_cancel_left]

theorem digs_succ (s n : ℕ) : (List.range (n + 1)).map (fun i => s / 16 ^ i % 16) =
    s % 16 :: (List.range n).map (fun i => (s / 16) / 16 ^ i % 16) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    show s / 16 ^ (i + 1) % 16 = _
    rw [pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem dvd_sq_sub_one_of_dvd_sub_one_or_add_one {p q : ℕ} (h : p ∣ q - 1 ∨ p ∣ q + 1) : p ∣ q ^ 2 - 1 := by
  have e : q ^ 2 - 1 = (q + 1) * (q - 1) := by simpa using Nat.sq_sub_sq q 1
  rw [e]
  rcases h with h | h
  · exact h.mul_left _
  · exact h.mul_right _

theorem e16_arith_eight_dvd_sq_sub_one {q : ℕ} (hq : q % 4 = 1) (i : ℕ) :
    8 ∣ q ^ (2 * i) - 1 := by
  have h2 : 8 ∣ q ^ 2 - 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, q = 4 * k + 1 := ⟨q / 4, by omega⟩
    have e : (4 * k + 1) ^ 2 = 8 * (k * (2 * k + 1)) + 1 := by ring
    rw [e, Nat.add_sub_cancel]
    exact dvd_mul_right 8 _
  have h3 : q ^ 2 - 1 ∣ (q ^ 2) ^ i - 1 ^ i := Nat.sub_dvd_pow_sub_pow _ _ _
  rw [one_pow, ← pow_mul] at h3
  exact dvd_trans h2 h3

theorem eight_le_two_pow {m : ℕ} (hm : 3 ≤ m) : 8 ≤ 2 ^ m :=
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm

lemma eight_one_pow_mod_five (i : ℕ) : 81 ^ i % 5 = 1 := by
  rw [Nat.pow_mod]
  norm_num

lemma eight_one_pow_mod_sixteen (i : ℕ) : 81 ^ i % 16 = 1 := by
  rw [Nat.pow_mod]
  norm_num

theorem eq_of_dvd_twentySeven {n : ℕ} (h : n ∣ 3 ^ 3) : n = 1 ∨ n = 3 ∨ n = 9 ∨ n = 27 := by
  obtain ⟨m, hm, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 h
  interval_cases m <;> simp

theorem eq_two_of_pow {a j : ℕ} (hj : 1 ≤ j) (h : a ^ j = 2) : a = 2 := by
  have hd : a ∣ 2 := by rw [← h]; exact dvd_pow_self a (by omega)
  rcases Nat.prime_two.eq_one_or_self_of_dvd a hd with rfl | rfl
  · simp at h
  · rfl

theorem exists_bit_ne {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : a ≠ b) :
    ∃ z < n, a.testBit z ≠ b.testBit z := by
  by_contra hc
  push Not at hc
  apply h
  apply Nat.eq_of_testBit_eq
  intro z
  by_cases hz : z < n
  · exact hc z hz
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem false_of_pow_lt {p a b N : ℕ} (hp : 2 ≤ p) (hab : a < b) (h1 : p ^ b ≤ N)
    (h2 : N ≤ p ^ a) : False := by
  have := Nat.pow_lt_pow_right (by omega : 1 < p) hab
  omega

lemma fepome_dvd_of_pow_sub_one_dvd {a m n : ℕ} (hm : 0 < m) (ha : 1 < a) (h : a ^ m - 1 ∣ a
    ^ n - 1) : m ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have hmod1 : a ^ m ≡ 1 [MOD a ^ m - 1] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    rw [Nat.cast_sub (Nat.one_le_pow m a (by omega)), Nat.cast_one]
    ring
  have hmodq : (a ^ m) ^ (n / m) ≡ 1 [MOD a ^ m - 1] := by
    simpa using hmod1.pow (n / m)
  have hmodmul : (a ^ m) ^ (n / m) * a ^ (n % m) ≡ a ^ (n % m) [MOD a ^ m - 1] := by
    simpa using hmodq.mul (Nat.ModEq.refl (a ^ (n % m)))
  have hn_eq : (a ^ m) ^ (n / m) * a ^ (n % m) = a ^ n := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hmodn : a ^ n ≡ 1 [MOD a ^ m - 1] := by
    have h' : (↑(a ^ m - 1) : ℤ) ∣ ↑(a ^ n - 1) := by exact_mod_cast h
    rw [Nat.cast_sub (Nat.one_le_pow n a (by omega)), Nat.cast_one] at h'
    rw [Nat.modEq_iff_dvd]
    have hneg : (↑(a ^ m - 1) : ℤ) ∣ -((↑(a ^ n) : ℤ) - 1) := dvd_neg.mpr h'
    simpa only [neg_sub, Int.natCast_one] using hneg
  have hmodr : a ^ (n % m) ≡ 1 [MOD a ^ m - 1] := by
    have h2 : (a ^ m) ^ (n / m) * a ^ (n % m) ≡ 1 [MOD a ^ m - 1] := by
      rw [hn_eq]; exact hmodn
    exact hmodmul.symm.trans h2
  have hApos : 0 < a ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.pos_iff_ne_zero.mp hm) ha)
  have hdvd : a ^ m - 1 ∣ a ^ (n % m) - 1 := by
    by_cases hA1 : a ^ m - 1 = 1
    · rw [hA1]; exact one_dvd _
    · have hle : 1 ≤ a ^ m - 1 := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hApos)
      have hAgt : 1 < a ^ m - 1 := Nat.lt_of_le_of_ne hle (Ne.symm hA1)
      have hmod : a ^ (n % m) % (a ^ m - 1) = 1 := by
        have hh := hmodr
        change a ^ (n % m) % (a ^ m - 1) = 1 % (a ^ m - 1) at hh
        rwa [Nat.mod_eq_of_lt hAgt] at hh
      rw [Nat.dvd_iff_mod_eq_zero]
      have hdec := Nat.div_add_mod (a ^ (n % m)) (a ^ m - 1)
      rw [hmod] at hdec
      have hsub : a ^ (n % m) - 1 = (a ^ m - 1) * (a ^ (n % m) / (a ^ m - 1)) := by omega
      rw [hsub, Nat.mul_mod_right]
  have hlt : a ^ (n % m) < a ^ m := Nat.pow_lt_pow_right ha (Nat.mod_lt _ hm)
  have hltA : a ^ (n % m) - 1 < a ^ m - 1 :=
    Nat.sub_lt_sub_right (Nat.one_le_pow (n % m) a (by omega)) hlt
  have hzero : a ^ (n % m) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hltA
  have hle2 : a ^ (n % m) ≤ 1 := Nat.sub_eq_zero_iff_le.mp hzero
  have hge : 1 ≤ a ^ (n % m) := Nat.one_le_pow (n % m) a (by omega)
  have h1 : a ^ (n % m) = 1 := le_antisymm hle2 hge
  by_contra hr
  have h2 : 1 < a ^ (n % m) := Nat.one_lt_pow hr ha
  omega

theorem ff_toNat : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := rfl

theorem fld_low {a K W c c' : ℕ} (_ha : a < 2 ^ (W * c)) (hc : c' < c) :
    (a + K * 2 ^ (W * c)) / 2 ^ (W * c') % 2 ^ W = a / 2 ^ (W * c') % 2 ^ W := by
  have e : K * 2 ^ (W * c) = 2 ^ (W * c') * (K * 2 ^ (W * (c - c'))) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (W * c')), Nat.mul_assoc, ← Nat.pow_add]
    congr 2
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  have e2 : K * 2 ^ (W * (c - c')) = 2 ^ W * (K * 2 ^ (W * (c - c' - 1))) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ W), Nat.mul_assoc, ← Nat.pow_add]
    congr 2
    have : c - c' = (c - c' - 1) + 1 := by omega
    rw [this, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    simp
  rw [e2, Nat.add_mul_mod_self_left]

theorem fld_top {W v s j : ℕ} (hW : W < 2 ^ (s * j)) (hv : v < 2 ^ s) :
    (W + v * 2 ^ (s * j)) / 2 ^ (s * j) % 2 ^ s = v := by
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hW, Nat.zero_add,
    Nat.mod_eq_of_lt hv]

theorem foldl_pow_acc (l : List ℕ) : ∀ acc, l.foldl (fun m i => m + 2 ^ i) acc =
    acc + l.foldl (fun m i => m + 2 ^ i) 0 := by
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih (acc + 2 ^ a), ih (0 + 2 ^ a)]
    omega

theorem four_dvd_pow_two_mul {f k : ℕ} (hf : 1 ≤ f) (hk : 2 ≤ k) : 4 ∣ (2 ^ f) ^ k := by
  rw [← pow_mul]
  exact (pow_dvd_pow 2 (by nlinarith) : 2 ^ 2 ∣ 2 ^ (f * k))

theorem four_pow_eq_sq (N : ℕ) : (4 : ℕ) ^ N = (2 ^ N) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem ggK1Abu_two_pow_lt_four {nf : ℕ} (hnf : 1 ≤ nf) : 2 ^ nf < 4 ↔ nf = 1 := by
  constructor
  · intro h
    by_contra hne
    have h2 : 2 ≤ nf := by omega
    have hle : 2 ^ 2 ≤ 2 ^ nf := Nat.pow_le_pow_right (by norm_num) h2
    norm_num at hle
    omega
  · rintro rfl
    norm_num

theorem ggK1Abu_two_pow_lt_three {nf : ℕ} (hnf : 1 ≤ nf) : 2 ^ nf < 3 ↔ nf = 1 := by
  constructor
  · intro h
    by_contra hne
    have h2 : 2 ≤ nf := by omega
    have hle : 2 ^ 2 ≤ 2 ^ nf := Nat.pow_le_pow_right (by norm_num) h2
    norm_num at hle
    omega
  · rintro rfl
    norm_num

theorem ggKGNo_pow_sub_one_ne_zero {q d : ℕ} (hq : 1 < q) (hd : d ≠ 0) :
    q ^ d - 1 ≠ 0 := by
  have h : 1 < q ^ d := one_lt_pow₀ hq hd
  omega

theorem i112b_bound_A
    {Q : ℕ} (hQ : 19 ≤ Q) :
    1100000000 ≤ Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 - 1)) / 3 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h1 : 6859 ≤ Q ^ 3 := by
    calc 6859 = 19 ^ 3 := by norm_num
      _ ≤ Q ^ 3 := Nat.pow_le_pow_left hQ 3
  have h2 : 360 ≤ Q ^ 2 - 1 := by
    have : 361 ≤ Q ^ 2 := by
      calc 361 = 19 ^ 2 := by norm_num
        _ ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
    omega
  have h3 : 6858 ≤ Q ^ 3 - 1 := by omega
  calc 1100000000 * 3 ≤ 6859 * (360 * 6858) := by norm_num
    _ ≤ Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 - 1)) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)

theorem i61_not_two_dvd_two_pow_add_one {n : ℕ} (hn : 1 ≤ n) :
    ¬ 2 ∣ 2 ^ n + 1 := by
  have hodd : Odd (2 ^ n + 1) := by
    have h : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.odd_iff]
    omega
  exact hodd.not_two_dvd_nat

theorem ineq_t_A2B2 {x : ℕ} (hx : 2 ≤ x) : 3 * (x ^ 6 - 1) < x ^ 8 - 1 := by
  have h4 : 4 ≤ x ^ 2 := by nlinarith
  have h8 : 4 * x ^ 6 ≤ x ^ 8 := by
    have e : x ^ 8 = x ^ 2 * x ^ 6 := by ring
    rw [e]
    exact Nat.mul_le_mul h4 (le_refl _)
  have h6 : 0 < x ^ 6 := pow_pos (by omega) 6
  omega

theorem k335vcl_sub_ne_zero {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) : q ^ i - 1 ≠ 0 := by
  have h1 : 2 ≤ 2 ^ i := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hi
  have h2 : 2 ≤ q ^ i := le_trans h1 (Nat.pow_le_pow_left hq i)
  omega

theorem l04fHL3_not_dvd_both (m : ℕ) : ¬ (3 ∣ 2 ^ m - 1 ∧ 3 ∣ 2 ^ m + 1) := by
  rintro ⟨h1, h2⟩
  have h3 : 3 ∣ 2 := by
    have hsub := Nat.dvd_sub h2 h1
    have hpos : 0 < 2 ^ m := by positivity
    rwa [show 2 ^ m + 1 - (2 ^ m - 1) = 2 by omega] at hsub
  norm_num at h3

theorem l2c_two_pow_ne_nine {n : ℕ} (hn : 1 ≤ n) : 2 ^ n ≠ 9 := by
  intro h
  have he : Even (2 ^ n) := Even.pow_of_ne_zero even_two (by omega : n ≠ 0)
  obtain ⟨k, hk⟩ := he
  omega

theorem l3u3_inn_three_mul_ne_sl2_plus {q : ℕ} (hq : 2 ≤ q) : 3 * (q ^ 6 - 1) ≠ (q ^ 2 - 1) * (q ^ 3 + 1) := by
  intro h
  have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h6 : 1 ≤ q ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hz : (3 : ℤ) * ((q : ℤ) ^ 6 - 1) = ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 3 + 1) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast [Nat.cast_sub h1, Nat.cast_sub h6] at this
    linarith
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
  nlinarith [pow_pos (show (0 : ℤ) < q by linarith) 5, pow_pos (show (0 : ℤ) < q by linarith) 2,
    pow_pos (show (0 : ℤ) < q by linarith) 3]

theorem land_lit (x k m : ℕ) (hm : m = 2 ^ k - 1) : Nat.land x m = x % 2 ^ k := by
  subst hm
  exact Nat.and_two_pow_sub_one_eq_mod x k

theorem le_two_of_two_pow_dvd_sixty {a : ℕ} (h : 2 ^ a ∣ 60) : a ≤ 2 := by
  by_contra ha
  push Not at ha
  have h8 : 2 ^ 3 ∣ 2 ^ a := pow_dvd_pow 2 ha
  have := h8.trans h
  norm_num at this

theorem line_three_dvd_cube {n : ℕ} (h : 3 ∣ 2 ^ n + 1) :
    3 ∣ 2 ^ (3 * n) + 1 := by
  obtain ⟨k, hk⟩ := h
  have hk1 : 1 ≤ k := by
    have : 0 < 2 ^ n + 1 := by positivity
    omega
  have hk' : 2 ^ n = 3 * (k - 1) + 2 := by omega
  have hcube : 2 ^ (3 * n) = (3 * (k - 1) + 2) ^ 3 := by
    rw [show 3 * n = n * 3 by omega, pow_mul, hk']
  have hform : (3 * (k - 1) + 2) ^ 3 + 1 =
      3 * (9 * (k - 1) ^ 3 + 18 * (k - 1) ^ 2 + 12 * (k - 1) + 3) := by ring
  rw [hcube, hform]
  exact dvd_mul_right 3 _

theorem lor_lt {x y N : ℕ} (hx : x < 2 ^ N) (hy : y < 2 ^ N) : Nat.lor x y < 2 ^ N :=
  Nat.or_lt_two_pow hx hy

theorem lor_shl_mod (a b k : ℕ) : (a ||| b <<< k) % 2 ^ k = a % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · simp [hi]
  · simp [hi]

theorem lred3_le_three_of_two_pow_dvd {k : ℕ} (h : 2 ^ k ∣ 360) : k ≤ 3 := by
  by_contra hk
  have h4 : 2 ^ 4 ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
  exact absurd (h4.trans h) (by decide)

theorem lt64B (x : UInt64) : x.toNat < 2 ^ 64 := x.toNat_lt

theorem lt_pow_of {c k i : ℕ} (hc : c < 2 ^ k) (h : k ≤ i) : c < 2 ^ i :=
  lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) h)

theorem lt_two_pow_of_pos_q0 {n : Nat} (hn : 0 < n) : (1 : Nat) < 2 ^ n := by
  have h := Nat.pow_lt_pow_right (by norm_num : (1 : Nat) < 2) hn
  rwa [pow_zero] at h

theorem lt_two_pow_pred {n : ℕ} (hn : 3 ≤ n) : n < 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
      have h1 : k + 4 < 2 * (k + 3) := by omega
      have h2 : 2 * (k + 3) < 2 ^ (k + 3) := by
        have h3 : k + 3 < 2 ^ (k + 2) := ih (by omega)
        rw [pow_succ, mul_comm (2 ^ (k + 2)) 2]
        exact Nat.mul_lt_mul_of_pos_left h3 (by norm_num : 0 < 2)
      have h4 : Nat.succ k + 3 - 1 = k + 3 := by omega
      rw [h4]
      exact lt_trans h1 h2

theorem ltrca_two_pow_sq_sub_one (n : ℕ) :
    (2 ^ n) ^ 2 - 1 = (2 ^ n - 1) * (2 ^ n + 1) := by
  rw [mul_comm, ← Nat.sq_sub_sq (2 ^ n) 1]

theorem m20_eq : (1048575 : ℕ) = 2 ^ 20 - 1 := rfl

theorem mod_pow_div_mod {a B k w : Nat} (h : k + w ≤ B) :
    (a % 2 ^ B) / 2 ^ k % 2 ^ w = a / 2 ^ k % 2 ^ w := by
  have hk : k ≤ B := by omega
  conv_rhs =>
    rw [show a = a % 2 ^ B + 2 ^ B * (a / 2 ^ B) from
      (Nat.mod_add_div a (2 ^ B)).symm]
  rw [show 2 ^ B * (a / 2 ^ B) = 2 ^ k * (2 ^ (B - k) * (a / 2 ^ B)) by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hk]]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
  rw [show 2 ^ (B - k) = 2 ^ w * 2 ^ (B - k - w) by
    rw [← Nat.pow_add]
    congr 1
    omega]
  rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]

lemma mod_three_eq_one_of_dvd_sub_one {n : ℕ} (h : 3 ∣ 2 ^ n - 1) :
    2 ^ n % 3 = 1 := by
  obtain ⟨k, hk⟩ := h
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hk' : 2 ^ n = 3 * k + 1 := by omega
  rw [hk', Nat.add_comm, Nat.add_mul_mod_self_left]

theorem mod_three_eq_one_of_pow_three {r : ℕ} (h : r ^ 3 % 3 = 1) : r % 3 = 1 := by
  rw [Nat.pow_mod] at h
  set m := r % 3 with hm
  have hlt : m < 3 := by rw [hm]; exact Nat.mod_lt _ (by norm_num)
  interval_cases m
  · norm_num at h
  · rfl
  · norm_num at h

theorem mod_three_of_dvd_two_pow_add_one {n : ℕ} (h3 : 3 ∣ 2 ^ n + 1) : 2 ^ n % 3 = 2 := by
  have h := Nat.mod_eq_zero_of_dvd h3
  omega

theorem nat_gcd_three_four_pow_add_one (k : ℕ) : Nat.gcd 3 (4 ^ k + 1) = 1 := by
  have hmod : (4 : ℕ) ^ k ≡ 1 [MOD 3] := by
    have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    simpa using Nat.ModEq.pow k h
  have hmod2 : (4 : ℕ) ^ k + 1 ≡ 2 [MOD 3] := by
    simpa using hmod.add_right 1
  have hnot : ¬ 3 ∣ 4 ^ k + 1 := by
    intro hd
    have h0 : (4 : ℕ) ^ k + 1 ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr hd
    rw [Nat.ModEq] at hmod2 h0
    norm_num at hmod2 h0
    omega
  exact (Nat.prime_three.coprime_iff_not_dvd.mpr hnot).gcd_eq_one

theorem ne_two_of_dvd_phiSix {p q : ℕ} (hpq : p ∣ q ^ 2 - q + 1) : p ≠ 2 := by
  rintro rfl
  have hle : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have h0 := (ZMod.natCast_eq_zero_iff _ 2).2 hpq
  rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one] at h0
  generalize (q : ZMod 2) = x at h0
  revert x
  decide

theorem ne_two_of_dvd_two_pow_add_one {p n : ℕ} (hn : 1 ≤ n) (h : p ∣ 2 ^ n + 1) :
    p ≠ 2 := by
  rintro rfl
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  omega

theorem nine_dvd_pow_three_add_one_of_mod_two {q : ℕ} (hq : q % 3 = 2) : 9 ∣ q ^ 3 + 1 := by
  have hr : q % 9 = 2 ∨ q % 9 = 5 ∨ q % 9 = 8 := by omega
  have h : q ^ 3 % 9 = 8 := by
    rcases hr with h | h | h <;> rw [Nat.pow_mod, h]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]

theorem nine_dvd_pow_three_sub_one_of_mod_one {q : ℕ} (hq : q % 3 = 1) : 9 ∣ q ^ 3 - 1 := by
  have hr : q % 9 = 1 ∨ q % 9 = 4 ∨ q % 9 = 7 := by omega
  have h : q ^ 3 % 9 = 1 := by
    rcases hr with h | h | h <;> rw [Nat.pow_mod, h]
  omega

lemma nine_pow_mod_eight (i : ℕ) : 9 ^ i % 8 = 1 := by
  rw [Nat.pow_mod]
  norm_num

theorem not_dvd_of_dvd_sq_sub_one {p q : ℕ} (hq : 1 ≤ q) (h : p ∣ q ^ 2 - 1)
    (hp1 : p ≠ 1) : ¬ p ∣ q := by
  intro hd
  have h2 : p ∣ q ^ 2 := hd.trans (dvd_pow_self q two_ne_zero)
  have h3 : p ∣ q ^ 2 - (q ^ 2 - 1) := Nat.dvd_sub h2 h
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  have : q ^ 2 - (q ^ 2 - 1) = 1 := by omega
  rw [this] at h3
  exact hp1 (Nat.dvd_one.1 h3)

lemma not_eleven_dvd_two_pow (e : ℕ) : ¬(11 ∣ 2 ^ e) := fun h =>
  absurd (Nat.prime_eleven.dvd_of_dvd_pow h) (by norm_num)

theorem not_three_dvd_sz_order (m : ℕ) :
    ¬ 3 ∣ ((2 ^ (2 * m + 1)) ^ 2 + 1) * (2 ^ (2 * m + 1)) ^ 2 * (2 ^ (2 * m + 1) - 1) := by
  have hq : 2 ^ (2 * m + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  generalize 2 ^ (2 * m + 1) = q at hq ⊢
  have hq2 : q ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hq]
  intro h
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
  · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
    · omega
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
      omega
  · omega

theorem not_three_dvd_two_pow_sub_one_of_add_one {f : ℕ}
    (h : 3 ∣ 2 ^ f + 1) : ¬ 3 ∣ 2 ^ f - 1 := by
  rintro ⟨k, hk⟩
  obtain ⟨l, hl⟩ := h
  have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
  omega

theorem or_top {a k : ℕ} (ha : a < 2 ^ k) : a ||| 2 ^ k = a + 2 ^ k := by
  have h := Nat.two_pow_add_eq_or_of_lt ha 1
  rw [Nat.mul_one] at h
  rw [Nat.or_comm, ← h, Nat.add_comm]

theorem orderPoly_mono {a b : ℕ} (h : a ≤ b) :
    a ^ 3 * (a ^ 2 - 1) * (a ^ 3 - 1) ≤ b ^ 3 * (b ^ 2 - 1) * (b ^ 3 - 1) :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h 3)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_left h 2) 1))
    (Nat.sub_le_sub_right (Nat.pow_le_pow_left h 3) 1)

theorem orderPoly_step {q : ℕ} (hq : 2 ≤ q) :
    q ^ 3 * (q ^ 2 - 1) * (q ^ 3 + 1) < (q + 1) ^ 3 * ((q + 1) ^ 2 - 1) * ((q + 1) ^ 3 - 1) := by
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hA : q ^ 3 * (q ^ 2 - 1) * (q ^ 3 + 1) < q ^ 3 * q ^ 2 * (q ^ 3 + 1) := by
    have hlt : q ^ 2 - 1 < q ^ 2 := by omega
    have hpos : 0 < q ^ 3 * (q ^ 3 + 1) := by positivity
    calc q ^ 3 * (q ^ 2 - 1) * (q ^ 3 + 1) = (q ^ 2 - 1) * (q ^ 3 * (q ^ 3 + 1)) := by ring
      _ < q ^ 2 * (q ^ 3 * (q ^ 3 + 1)) := Nat.mul_lt_mul_of_pos_right hlt hpos
      _ = q ^ 3 * q ^ 2 * (q ^ 3 + 1) := by ring
  have hB : q ^ 3 * q ^ 2 * (q ^ 3 + 1) ≤ (q + 1) ^ 3 * ((q + 1) ^ 2 - 1) * ((q + 1) ^ 3 - 1) := by
    have h1 : q ^ 3 ≤ (q + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : q ^ 2 ≤ (q + 1) ^ 2 - 1 := by
      have : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
      omega
    have h3 : q ^ 3 + 1 ≤ (q + 1) ^ 3 - 1 := by
      have : (q + 1) ^ 3 = q ^ 3 + 3 * q ^ 2 + 3 * q + 1 := by ring
      omega
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  exact lt_of_lt_of_le hA hB

theorem pow_eight_le_four_mul_N_plus {Q : ℕ} (hQ : 2 ≤ Q) :
    Q ^ 8 ≤ 4 * (Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 - 1))) := by
  have h1 : Q ^ 2 ≤ 2 * (Q ^ 2 - 1) := by
    have : 4 ≤ Q ^ 2 := by nlinarith
    omega
  have h2 : Q ^ 3 ≤ 2 * (Q ^ 3 - 1) := by
    have : 8 ≤ Q ^ 3 := by nlinarith [Nat.pow_le_pow_left hQ 3]
    omega
  have h3 : Q ^ 2 * Q ^ 3 ≤ (2 * (Q ^ 2 - 1)) * (2 * (Q ^ 3 - 1)) := Nat.mul_le_mul h1 h2
  calc Q ^ 8 = Q ^ 3 * (Q ^ 2 * Q ^ 3) := by ring
    _ ≤ Q ^ 3 * ((2 * (Q ^ 2 - 1)) * (2 * (Q ^ 3 - 1))) := Nat.mul_le_mul_left _ h3
    _ = 4 * (Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 - 1))) := by ring

lemma pow_mod_three_of_mod_eq_one {a m : ℕ} (ha : a % 3 = 1) : a ^ m % 3 = 1 := by
  rw [Nat.pow_mod, ha, one_pow]
  norm_num

lemma pow_n2 {k : ℕ} (hk : 3 ≤ k) : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
  rw [show k - 2 = k - 3 + 1 by omega, Nat.pow_succ']

theorem pow_sub_bit {d a t : Nat} (ha : a ≤ d) :
    (2 ^ d - 2 ^ a).testBit t = (decide (a ≤ t) && decide (t < d)) := by
  have e : 2 ^ d - 2 ^ a = (2 ^ (d - a) - 1) <<< a := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← Nat.pow_add, Nat.sub_add_cancel ha]
  rw [e, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  omega

theorem pow_three_sub_one_dvd_seven (k : ℕ) : 7 ∣ (2 ^ k) ^ 3 - 1 := by
  have h := Nat.sub_one_dvd_pow_sub_one (2 ^ 3) k
  have hpow : (2 ^ 3) ^ k = (2 ^ k) ^ 3 := by rw [← pow_mul, ← pow_mul]; ring
  rw [hpow] at h
  norm_num at h
  exact h

theorem pow_two_mul_sub_one (q x : ℕ) : q ^ (2 * x) - 1 = (q ^ x - 1) * (q ^ x + 1) := by
  have h := Nat.sq_sub_sq (q ^ x) 1
  rw [one_pow] at h
  rw [show q ^ (2 * x) = (q ^ x) ^ 2 by ring, h, mul_comm]

theorem prod_pow_two_mul_sub_one_ne_zero {q : ℕ} (hq : 2 ≤ q) {ks : List ℕ}
    (hks : ∀ k ∈ ks, k ≠ 0) : (ks.map fun k => q ^ (2 * k) - 1).prod ≠ 0 :=
  List.prod_ne_zero fun h => by
    obtain ⟨k, hk, hk0⟩ := List.mem_map.1 h
    exact Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by have := hks k hk; omega) (by omega)) hk0

theorem r4c_two_pow_mul (n : ℕ) : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by
  rw [two_mul, pow_add]

theorem s1422_nat_aux' (q : ℕ) (hq : 2 ≤ q) :
    (q ^ 2 - 1) * (q ^ 2 - q) / (q - 1) = q * (q ^ 2 - 1) := by
  have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : q ≤ q ^ 2 := by nlinarith
  have h3 : (q ^ 2 - 1) * (q ^ 2 - q) = q * (q ^ 2 - 1) * (q - 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)]
    ring
  exact Nat.div_eq_of_eq_mul_left (by omega) h3

lemma s3_gcd_six_dvd (n : ℕ) : Nat.gcd 6 (2 ^ n) ∣ 2 := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right 6 (2 ^ n))
  have h6 : 2 ^ j ∣ 6 := by rw [← hj]; exact Nat.gcd_dvd_left 6 (2 ^ n)
  rw [hj]
  rcases Nat.lt_or_ge j 2 with hlt | hge
  · simpa using pow_dvd_pow 2 (show j ≤ 1 by omega)
  · exact absurd (dvd_trans (pow_dvd_pow 2 hge) h6) (by norm_num)

theorem sec12J_two_pow_dvd {n : ℕ} (h : 2 ^ n ∣ 3600) : n ≤ 4 := by
  by_contra hn
  have hn5 : 5 ≤ n := by omega
  have h32 : (32 : ℕ) ∣ 2 ^ n := by
    have : 2 ^ n = 2 ^ 5 * 2 ^ (n - 5) := by rw [← pow_add]; congr 1; omega
    rw [this]; exact dvd_mul_right _ _
  exact (by norm_num : ¬ (32 : ℕ) ∣ 3600) (h32.trans h)

lemma sec7_two_lt_pow_pred (n : ℕ) (hn : 5 ≤ n) : 2 * n < 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have h2 : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
        calc 2 ^ (n + 1 - 1) = 2 ^ n := by rw [Nat.add_sub_cancel]
          _ = 2 ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
          _ = 2 ^ (n - 1) * 2 := pow_succ 2 (n - 1)
          _ = 2 * 2 ^ (n - 1) := by ring
      rw [h2]
      have h3 : n + 1 < 2 ^ (n - 1) := by omega
      omega

theorem shl_div_ge {j a : ℕ} (s : ℕ) (h : a ≤ j) : s * 16 ^ a / 16 ^ j = s / 16 ^ (j - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, Nat.add_sub_cancel_left, mul_comm (16 ^ a), Nat.mul_div_mul_right _ _ (by positivity)]

theorem shl_div_le {j a : ℕ} (s : ℕ) (h : j ≤ a) : s * 16 ^ a / 16 ^ j = s * 16 ^ (a - j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, Nat.add_sub_cancel_left, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by positivity)]

theorem shl_one_toNat (j : Nat) :
    ((1 : UInt64) <<< UInt64.ofNat (j % 64)).toNat = 2 ^ (j % 64) := by
  have hj : j % 64 < 64 := Nat.mod_lt _ (by omega)
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat']
  have e1 : j % 64 % 2 ^ 64 % 64 = j % 64 := by
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hj (by decide)), Nat.mod_eq_of_lt hj]
  rw [e1, UInt64.toNat_one, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hj)

theorem shr_zero_of_lt_cs {x k : Nat} (h : x < 2 ^ k) : x >>> k = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt h

theorem sixteen_dvd_two_pow {f : ℕ} (h : 4 ≤ f) : 16 ∣ 2 ^ f := by
  calc 16 = 2 ^ 4 := by norm_num
    _ ∣ 2 ^ f := pow_dvd_pow 2 h

theorem sixteen_le_two_pow_two_mul {n : ℕ} (hn : 2 ≤ n) : 16 ≤ 2 ^ (2 * n) := by
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem sixth_sub_one (q : ℕ) : q ^ 6 - 1 = (q ^ 3 - 1) * (q ^ 3 + 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have h1 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ hq
    have h6 : 1 ≤ q ^ 6 := Nat.one_le_pow _ _ hq
    zify [h1, h6]
    ring

theorem sl3Order_lt_su3Order {q : ℕ} (hq : 2 ≤ q) :
    q ^ 3 * (q ^ 2 - 1) * (q ^ 3 - 1) < q ^ 3 * (q ^ 2 - 1) * (q ^ 3 + 1) := by
  have hq2 : 4 ≤ q ^ 2 := by nlinarith
  have hpos : 0 < q ^ 3 * (q ^ 2 - 1) := Nat.mul_pos (by positivity) (by omega)
  exact Nat.mul_lt_mul_of_pos_left (by omega) hpos

theorem sq_mul_le_two_pow {p : ℕ} (hp : 3 ≤ p) {e : ℕ} (he : 2 ≤ e) :
    p ^ 2 * e ≤ 2 * p ^ e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  have key : ∀ k : ℕ, k + 2 ≤ 2 * 3 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; omega
  have h1 := key k
  have h2 : 3 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp k
  rw [pow_add]
  calc p ^ 2 * (k + 2) ≤ p ^ 2 * (2 * p ^ k) := Nat.mul_le_mul_left _ (h1.trans (by omega))
    _ = 2 * (p ^ k * p ^ 2) := by ring

theorem stL_two_pow_four_mul (p : ℕ) : 2 ^ (4 * p) = 16 ^ p := by
  rw [pow_mul]; norm_num

theorem su3Poly_lt {x y : ℕ} (hx : 2 ≤ x) (hxy : x < y) :
    x ^ 3 * (x ^ 2 - 1) * (x ^ 3 + 1) < y ^ 3 * (y ^ 2 - 1) * (y ^ 3 + 1) := by
  have h1 : x ^ 3 < y ^ 3 := Nat.pow_lt_pow_left hxy (by norm_num)
  have h2 : x ^ 2 - 1 ≤ y ^ 2 - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_left hxy.le 2) 1
  have h2pos : 0 < x ^ 2 - 1 := by
    have : 4 ≤ x ^ 2 := by nlinarith
    omega
  have h3 : x ^ 3 + 1 < y ^ 3 + 1 := by omega
  exact mul_lt_mul'' (mul_lt_mul h1 h2 h2pos (Nat.zero_le _)) h3 (Nat.zero_le _) (Nat.zero_le _)

theorem sz_order_lt {x y : ℕ} (hx : 2 ≤ x) (hxy : x < y) :
    x ^ 2 * (x - 1) * (x ^ 2 + 1) < y ^ 2 * (y - 1) * (y ^ 2 + 1) := by
  have h1 : x ^ 2 < y ^ 2 := Nat.pow_lt_pow_left hxy two_ne_zero
  have h2 : x - 1 < y - 1 := by omega
  have h3 : x ^ 2 + 1 < y ^ 2 + 1 := by omega
  exact mul_lt_mul'' (mul_lt_mul'' h1 h2 (Nat.zero_le _) (Nat.zero_le _)) h3 (Nat.zero_le _)
    (Nat.zero_le _)

theorem t112m_of_two_pow_mod_nine {i : ℕ} (h : 2 ^ i % 9 = 2 ∨ 2 ^ i % 9 = 5) :
    i % 2 = 1 ∧ i % 3 ≠ 0 := by
  have h6 : 2 ^ i % 9 = 2 ^ (i % 6) % 9 := by
    conv_lhs => rw [← Nat.div_add_mod i 6, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [h6] at h
  have hcases : i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 3 ∨ i % 6 = 4 ∨ i % 6 = 5 := by
    omega
  rcases hcases with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h <;> norm_num at h <;>
    omega

theorem testBit_eq_decide (x i : ℕ) : x.testBit i = decide (x / 2 ^ i % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq

theorem testBit_mod_two_zero (x t : Nat) : (x / 2 ^ t % 2).testBit 0 = x.testBit t := by
  have h := Nat.testBit_div_two_pow (n := t) x 0
  rw [Nat.zero_add] at h
  rw [← h, Nat.testBit_zero, Nat.testBit_zero, Nat.mod_mod]

theorem testBit_vecTerm (v M m j : ℕ) :
    (((v >>> m) &&& 1) * ((M >>> (m * 256)) &&& (2 ^ 248 - 1))).testBit j =
      (v.testBit m && (M.testBit (256 * m + j) && decide (j < 248))) := by
  have h1 : (v >>> m) &&& 1 = if v.testBit m then 1 else 0 := by
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ m) with h | h <;> simp [h]
  rw [h1]
  cases hb : v.testBit m
  · simp
  · simp only [ite_true, Nat.one_mul, Bool.true_and]
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.mul_comm m 256,
      Nat.add_comm (256 * m)]

theorem three_dvd_cube_add_one {q : ℕ} (h : q % 3 = 2) : 3 ∣ q ^ 3 + 1 := by
  have h3 : q ^ 3 % 3 = 2 := by simp [Nat.pow_mod, h]
  generalize q ^ 3 = r at h3 ⊢
  omega

theorem three_dvd_of_seven_dvd_two_pow_sub_one {n : ℕ} (h : 7 ∣ 2 ^ n - 1) : 3 ∣ n := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ^ n % 7 = 1 := by omega
  have h3 : 2 ^ n % 7 = 2 ^ (n % 3) % 7 := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h4 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 3 <;> simp at h3 <;> omega

lemma three_dvd_of_sq_dvd {m d e N : ℕ} (h : m * d = N) (hd : 0 < d)
    (hde : d ∣ e) (h3e : 3 ∣ e) (heN : e ^ 2 ∣ N) : 3 ∣ m := by
  have hdvd : 3 * d ∣ e * e := Nat.mul_dvd_mul h3e hde
  rw [pow_two] at heN
  have hN : 3 * d ∣ N := hdvd.trans heN
  rw [← h] at hN
  exact Nat.dvd_of_mul_dvd_mul_right hd hN

theorem three_dvd_sq_sub_one_of_mod_ne_zero {q : ℕ} (h : q % 3 ≠ 0) : 3 ∣ q ^ 2 - 1 := by
  have h2 : q ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have hr : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hr with hr | hr <;> simp [hr]
  generalize q ^ 2 = r at h2 ⊢
  omega

theorem three_le_of_dvd_two_pow_add_one {n : ℕ} (hn : 2 ≤ n)
    (h3 : 3 ∣ 2 ^ n + 1) : 3 ≤ n := by
  by_contra h
  have hn2 : n = 2 := by omega
  rw [hn2] at h3
  norm_num at h3

theorem three_le_pow {y p : ℕ} (hy3 : 3 ≤ y) (hp : 1 ≤ p) : 3 ≤ y ^ p :=
  calc 3 ≤ y := hy3
    _ = y ^ 1 := (pow_one y).symm
    _ ≤ y ^ p := Nat.pow_le_pow_right (by omega) hp

theorem to_pow_sub_pos {q k : ℕ} (hq : 2 ≤ q) (hk : k ≠ 0) : 0 < q ^ k - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow hk (by omega))

theorem two_le_of_dvd_two_pow_add_one {p n : ℕ} (hp5 : 5 ≤ p) (hpn : p ∣ 2 ^ n + 1) : 2 ≤ n := by
  by_contra h
  have hle := Nat.le_of_dvd (by positivity) hpn
  interval_cases n <;> omega

theorem two_le_of_three_dvd_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) (h : 3 ∣ 2 ^ n - 1) :
    2 ≤ n := by
  by_contra hlt
  have hn1 : n = 1 := by omega
  subst hn1
  norm_num at h

theorem two_lt_of_mod_three {m : ℕ} (hm : 1 ≤ m) (hq : 2 ^ m % 3 = 1) :
    2 < 2 ^ m := by
  have h2 : 2 ≤ 2 ^ m :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h2' : 2 ^ m ≠ 2 := fun h => by rw [h] at hq; norm_num at hq
  omega

theorem two_lt_two_pow_lin {f : ℕ} (hf : 2 ≤ f) : 2 < 2 ^ f :=
  lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hf : 2 ^ 2 ≤ 2 ^ f)

theorem two_pow_add_one_dvd_two_pow_two_mul_sub_one (n : ℕ) : 2 ^ n + 1 ∣ 2 ^ (2 * n) - 1 := by
  have h : 2 ^ (2 * n) - 1 = (2 ^ n + 1) * (2 ^ n - 1) := by
    rw [mul_comm, pow_mul, ← one_pow 2, Nat.sq_sub_sq]
    simp
  exact ⟨2 ^ n - 1, h⟩

theorem two_pow_add_xor {k c : Nat} (hc : c < 2 ^ k) : 2 ^ k + c = 2 ^ k ^^^ c := by
  have e := Nat.two_pow_add_eq_or_of_lt hc 1
  rw [Nat.mul_one] at e
  rw [e]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : k = j
  · subst h
    rw [Nat.testBit_lt_two_pow hc]
    simp
  · simp [h]

theorem two_pow_dvd_20160 {n : ℕ} (h : 2 ^ n ∣ 20160) : n ≤ 6 := by
  have h1 : 2 ^ n ∣ 2 ^ 6 * 315 := by norm_num; exact h
  have h2 : 2 ^ n ∣ 2 ^ 6 :=
    Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left n (by norm_num : Nat.Coprime 2 315)) h1
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h2

lemma two_pow_dvd_d4Two {b : ℕ} (h : 2 ^ b ∣ 174182400) : b ≤ 12 := by
  by_contra hb
  have h8192 : 8192 ∣ 2 ^ b := by
    have := Nat.pow_dvd_pow 2 (show 13 ≤ b by omega)
    simpa using this
  exact absurd (h8192.trans h) (by norm_num)

lemma two_pow_lt_of_lt {f i : ℕ} (hf : 2 ≤ f) (hi : i < f) : 2 ^ i < 2 ^ f - 1 := by
  have hmul : 2 ^ f = 2 * 2 ^ (f - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ f)]
    rw [pow_succ, mul_comm]
  have hle : 2 ^ i ≤ 2 ^ (f - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hge : 2 ≤ 2 ^ (f - 1) := by
    have h := Nat.one_lt_two_pow (by omega : f - 1 ≠ 0)
    omega
  omega

theorem two_pow_mod_six_plainOrd (k : ℕ) :
    2 ^ (2 * k + 1) % 6 = 2 ∧ 2 ^ (2 * k + 2) % 6 = 4 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have e1 : 2 ^ (2 * (k + 1) + 1) = 2 ^ (2 * k + 1) * 4 := by ring
    have e2 : 2 ^ (2 * (k + 1) + 2) = 2 ^ (2 * k + 2) * 4 := by ring
    rw [e1, e2]
    omega

theorem two_pow_mono {m n : Nat} (h : m ≤ n) : 2 ^ m ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide) h

lemma two_pow_ne_zero (m : ℕ) : 2 ^ m ≠ 0 := by
  positivity

theorem two_pow_pred {w : Nat} (hw : 0 < w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]

theorem two_pow_sq_sub_one_eq (n : ℕ) : (2 ^ n) ^ 2 - 1 = (2 ^ n + 1) * (2 ^ n - 1) := by
  rw [← Nat.sq_sub_sq, one_pow]

theorem two_pow_sub_one_dvd_two_pow_two_mul_sub_one (n : ℕ) : 2 ^ n - 1 ∣ 2 ^ (2 * n) - 1 := by
  have h := Nat.sub_dvd_pow_sub_pow (2 ^ n) 1 2
  rwa [one_pow, ← pow_mul, mul_comm] at h

lemma two_pow_sub_one_mul (f : ℕ) :
    (2 ^ f - 1) * (2 ^ f + 1) = 2 ^ (2 * f) - 1 := by
  rw [mul_comm, ← Nat.mul_self_sub_mul_self_eq (2 ^ f) 1]
  norm_num
  rw [← pow_add, ← two_mul]

theorem txe_pow_pred_le_pow_sub_one {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    q ^ (k - 1) ≤ q ^ k - 1 := by
  have hXpos : 1 ≤ q ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hpow : q ^ k = q ^ (k - 1) * q := by
    conv_lhs => rw [← hk']
    rw [pow_succ]
  rw [hpow]
  have hmul : q ^ (k - 1) * 2 ≤ q ^ (k - 1) * q := Nat.mul_le_mul_left _ hq
  have h2 : q ^ (k - 1) * 2 = q ^ (k - 1) + q ^ (k - 1) := by ring
  have : q ^ (k - 1) + 1 ≤ q ^ (k - 1) * q := by
    calc q ^ (k - 1) + 1 ≤ q ^ (k - 1) + q ^ (k - 1) := Nat.add_le_add_left hXpos _
      _ = q ^ (k - 1) * 2 := h2.symm
      _ ≤ q ^ (k - 1) * q := hmul
  omega

lemma uc22pwsu3_coprime_two_pow {f : ℕ} (hf : 1 ≤ f) : (2 ^ f - 1).Coprime (2 ^ f + 1) := by
  have heven : Even (2 ^ f : ℕ) := (even_two : Even (2 : ℕ)).pow_of_ne_zero (by omega)
  have hodd : Odd (2 ^ f - 1) := Nat.Even.sub_odd Nat.one_le_two_pow heven odd_one
  have hsplit : 2 ^ f + 1 = (2 ^ f - 1) + 2 := by
    have := Nat.one_le_two_pow (n := f)
    omega
  rw [hsplit, Nat.coprime_self_add_right]
  exact hodd.coprime_two_right

lemma xor_lt_dyadic {x y b : ℕ} (hx : 2 ^ b ≤ x) (hx' : x < 2 ^ (b + 1))
    (hy : 2 ^ b ≤ y) (hy' : y < 2 ^ (b + 1)) : x ^^^ y < 2 ^ b := by
  have hlt : x ^^^ y < 2 ^ (b + 1) := Nat.xor_lt_two_pow hx' hy'
  have hbit : (x ^^^ y).testBit b = false := by
    rw [Nat.testBit_xor, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hx hx',
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hy hy']
    rfl
  by_contra h
  have hge : 2 ^ b ≤ x ^^^ y := Nat.le_of_not_lt h
  have htrue := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hge hlt
  rw [hbit] at htrue
  exact Bool.false_ne_true htrue

set_option exponentiation.threshold 1024 in
theorem xor_pow_lt {r g : ℕ} (h1 : r < 2 ^ 1024) (hg : g < 1024) : r ^^^ 2 ^ g < 2 ^ 1024 :=
  Nat.xor_lt_two_pow h1 (Nat.pow_lt_pow_right Nat.one_lt_two hg)

section

open Matrix
variable {n : ℕ} {d : ℕ}

theorem pair_ne (hn : 2 ≤ n) : (d, 2 ^ n) ≠ (3, 2) := by
  intro he
  have h2 : 2 ^ n = 2 := congrArg Prod.snd he
  have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

end

end

end CFSG

end

namespace CFSG.Quasithin.Vol2.Ch11.SecE.C10KH

public theorem three_dvd_pow_even_sub_one (k j : ℕ) : 3 ∣ (2 ^ k) ^ (2 * j) - 1 := by
  have e : (2 ^ k) ^ (2 * j) = (2 ^ (k * j)) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [e]
  exact three_dvd_sq_sub_one (k * j)

end CFSG.Quasithin.Vol2.Ch11.SecE.C10KH

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.Ctx23L

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p20v_exists_prime_dvd_sub_one {m : ℕ} (hm : 2 ≤ m) :
    ∃ r : ℕ, r.Prime ∧ r ∣ 2 ^ m - 1 := by
  have hne : 2 ^ m - 1 ≠ 1 := by
    have h4le : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have hdecomp : 2 ^ m = (2 ^ m - 1) + 1 :=
      (Nat.sub_add_cancel Nat.one_le_two_pow).symm
    intro h
    rw [h] at hdecomp
    omega
  exact Nat.exists_prime_and_dvd hne

end CFSG.LocalAnalysis.UniquenessCase.UC22.Ctx23L

namespace CFSG.Quasithin.D35Chk

end CFSG.Quasithin.D35Chk

namespace CFSG.StandardType.SCFourCover

public theorem gcd_six_of_odd_plainOrd {m : ℕ} (hm : Odd m) : Nat.gcd 6 (2 ^ m + 1) = 3 := by
  obtain ⟨k, rfl⟩ := hm
  have h := (two_pow_mod_six_plainOrd k).1
  rw [Nat.gcd_rec 6 (2 ^ (2 * k + 1) + 1), show (2 ^ (2 * k + 1) + 1) % 6 = 3 by omega]
  norm_num

end CFSG.StandardType.SCFourCover

namespace CFSG.Certificates.Co1D

public theorem byte_concat {A B p i : ℕ} (hA : A < 256 ^ p) :
    (A + B * 256 ^ p) / 256 ^ i % 256 =
      if i < p then A / 256 ^ i % 256 else B / 256 ^ (i - p) % 256 := by
  split_ifs with hi
  · exact byte_add_high hi
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    have e : (A + B * 256 ^ p) / 256 ^ (p + j) = B / 256 ^ j := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm B,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hA, Nat.zero_add]
    rw [e, Nat.add_sub_cancel_left]

end CFSG.Certificates.Co1D

namespace CFSG.ComponentClassification.CatFC.DS81.ClArith

public theorem not_twentythree_dvd_two_pow_add_one (m : ℕ) : ¬ 23 ∣ 2 ^ m + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, two_pow_mod_of_two_pow_eleven (by norm_num) m]
  have h := Nat.mod_lt m (by norm_num : 0 < 11)
  generalize m % 11 = r at h ⊢
  interval_cases r <;> decide

end CFSG.ComponentClassification.CatFC.DS81.ClArith

namespace CFSG.ComponentClassification.CatFC.DS81.ClArith

public theorem twentythree_dvd_two_pow_sub_one_iff (m : ℕ) : 23 ∣ 2 ^ m - 1 ↔ 11 ∣ m := by
  rw [dvd_two_pow_sub_one_iff_mod, two_pow_mod_of_two_pow_eleven (by norm_num) m,
    Nat.dvd_iff_mod_eq_zero]
  have h := Nat.mod_lt m (by norm_num : 0 < 11)
  generalize m % 11 = r at h ⊢
  interval_cases r <;> decide

end CFSG.ComponentClassification.CatFC.DS81.ClArith

namespace CFSG.ComponentClassification.CatFC.KGHS3

public theorem rest_three_dvd_sq {q : ℕ} (hq3 : ¬ 3 ∣ q) (j : ℕ) : 3 ∣ q ^ (2 * j) - 1 :=
  (rest_three_dvd_sq_sub_one hq3).trans (rest_sq_sub_one_dvd q j)

end CFSG.ComponentClassification.CatFC.KGHS3

namespace CFSG.Certificates.McLLab

public theorem canon_iff {d p : ℕ} : Nat.shiftRight p (Nat.mul 6 d) = 0 ↔ p < 64 ^ d := by
  rw [sh_div, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
  change p < 2 ^ (6 * d) ↔ _
  rw [pow_mul]
  norm_num

end CFSG.Certificates.McLLab

namespace CFSG.StandardType.SCFourCover

public theorem gcd_six_le_twAOrder {g n : ℕ} (hn : 1 ≤ n) (hgn : g ∣ n) :
    Nat.gcd 6 (2 ^ n + 1) ≤ Nat.gcd 6 (2 ^ g + 1) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := (two_pow_mod_six_plainOrd j).2
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, Nat.gcd_rec 6 (2 ^ (2 * j + 2) + 1),
      show (2 ^ (2 * j + 2) + 1) % 6 = 5 by omega]
    calc Nat.gcd 5 6 = 1 := by norm_num
      _ ≤ Nat.gcd 6 (2 ^ g + 1) := Nat.gcd_pos_of_pos_left _ (by norm_num)
  · rw [gcd_six_of_odd_plainOrd (odd_two_mul_add_one k),
      gcd_six_of_odd_plainOrd (Odd.of_dvd_nat (odd_two_mul_add_one k) hgn)]

end CFSG.StandardType.SCFourCover

namespace CFSG.Quasithin.A318Excl

public theorem odd_two_pow_add_one' {m : ℕ} (hm : 1 ≤ m) : Odd (2 ^ m + 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ]
  exact ⟨2 ^ m', by ring⟩

end CFSG.Quasithin.A318Excl

namespace CFSG.KS.SporSch.Co1Rank

public theorem xor_lt {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : Nat.xor a b < 2 ^ n :=
  Nat.xor_lt_two_pow ha hb

end CFSG.KS.SporSch.Co1Rank

namespace CFSG.Quasithin.A318Excl

public theorem odd_two_pow_sub_one' {m : ℕ} (hm : 1 ≤ m) : Odd (2 ^ m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ]
  have : 1 ≤ 2 ^ m' := Nat.one_le_two_pow
  exact ⟨2 ^ m' - 1, by omega⟩

end CFSG.Quasithin.A318Excl

namespace CFSG.CGT.PushingUpLit.BHS

public theorem two_mul_le_two_pow (s : ℕ) : 2 * s ≤ 2 ^ s := by
  rcases Nat.lt_or_ge s 3 with h | h
  · interval_cases s <;> norm_num
  · exact (two_pow_gt_two_mul s h).le

end CFSG.CGT.PushingUpLit.BHS

namespace CFSG.KC.Pack

public theorem fld_lt (q o r : Nat) : Nat.land (Nat.shiftRight q o) (2 ^ r - 1) < 2 ^ r := by
  rw [fld_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos r)

end CFSG.KC.Pack
