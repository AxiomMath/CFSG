module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.LawfulXor.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Ring.RingNF
public import Init.Classical
public import Init.Core
public import Init.Data.Bool
public import Init.Data.ByteArray.Basic
public import Init.Data.ByteArray.Lemmas
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Ord.Basic
public import Init.Data.Order.Ord
public import Init.Data.Rat.Basic
public import Init.Data.UInt.Basic
public import Init.Data.UInt.BasicAux
public import Init.Data.UInt.Bitwise
public import Init.Data.UInt.Lemmas
public import Init.Data.Zero
public import Init.GetElem
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.WF
public import Mathlib.Computability.Reduce

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.Init`

Lemmas about notions from `Mathlib.Data.Nat.Init` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem addMul_lt {r i m n : ℕ} (hi : i < r) (hm : m < n) : i + r * m < r * n :=
  calc i + r * m < r + r * m := by omega
    _ = r * (m + 1) := by ring
    _ ≤ r * n := Nat.mul_le_mul_left _ hm

theorem add_eq_lor_add_land (a b : ℕ) : a + b = (a ||| b) + (a &&& b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have ih' := ih (a / 2) (by omega) (b / 2)
      have h1 : (a ||| b) / 2 = a / 2 ||| b / 2 := Nat.or_div_two
      have h2 : (a &&& b) / 2 = a / 2 &&& b / 2 := Nat.and_div_two
      have h3 : (a ||| b) % 2 = 1 ↔ a % 2 = 1 ∨ b % 2 = 1 := Nat.or_mod_two_eq_one
      have h4 : (a &&& b) % 2 = 1 ↔ a % 2 = 1 ∧ b % 2 = 1 := Nat.and_mod_two_eq_one
      have e1 := Nat.div_add_mod (a ||| b) 2
      have e2 := Nat.div_add_mod (a &&& b) 2
      have e3 := Nat.div_add_mod a 2
      have e4 := Nat.div_add_mod b 2
      have p1 := Nat.mod_lt (a ||| b) (by decide : 2 > 0)
      have p2 := Nat.mod_lt (a &&& b) (by decide : 2 > 0)
      have p3 := Nat.mod_lt a (by decide : 2 > 0)
      have p4 := Nat.mod_lt b (by decide : 2 > 0)
      by_cases ha2 : a % 2 = 1 <;> by_cases hb2 : b % 2 = 1
      · have x1 := h3.2 (Or.inl ha2)
        have x2 := h4.2 ⟨ha2, hb2⟩
        omega
      · have x1 := h3.2 (Or.inl ha2)
        have x2 : (a &&& b) % 2 ≠ 1 := fun h => hb2 (h4.1 h).2
        omega
      · have x1 := h3.2 (Or.inr hb2)
        have x2 : (a &&& b) % 2 ≠ 1 := fun h => ha2 (h4.1 h).1
        omega
      · have x1 : (a ||| b) % 2 ≠ 1 := fun h => by rcases h3.1 h with h | h <;> contradiction
        have x2 : (a &&& b) % 2 ≠ 1 := fun h => ha2 (h4.1 h).1
        omega

theorem add_eq_or {a b : ℕ} (h : a &&& b = 0) : a + b = a ||| b := by
  have ha : a < 2 ^ (a + b) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : b < 2 ^ (a + b) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hxy : BitVec.ofNat (a + b) a &&& BitVec.ofNat (a + b) b = 0#(a + b) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, h]
  have h1 := BitVec.toNat_add_of_and_eq_zero hxy
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hxy, BitVec.toNat_or, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1.symm

theorem add_mul_xor {a b : ℕ} (c d : ℕ) (ha : a < 4096) (hb : b < 4096) :
    (a + 4096 * c) ^^^ (b + 4096 * d) = (a ^^^ b) + 4096 * (c ^^^ d) := by
  have ha' : a < 2 ^ 12 := ha
  have hb' : b < 2 ^ 12 := hb
  have e : ∀ x y : ℕ, x + 4096 * y = 2 ^ 12 * y + x := fun x y => by rw [Nat.add_comm]; rfl
  rw [e, e, e]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add c ha', Nat.testBit_two_pow_mul_add d hb',
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow ha' hb'), Nat.testBit_xor, Nat.testBit_xor]
  split_ifs <;> rfl

theorem andLoop_le (z : ℕ) (g : ℕ → ℕ) : ∀ n,
    Nat.rec (motive := fun _ => ℕ) z (fun t acc => Nat.land acc (g t)) n ≤ z
  | 0 => le_rfl
  | n + 1 => Nat.le_trans Nat.and_le_left (andLoop_le z g n)

theorem bit_lt_two (gout l : ℕ) : Nat.land (Nat.shiftRight gout l) 1 < 2 :=
  Nat.lt_succ_of_le Nat.and_le_right

theorem chain_down {m : ℕ} (Φ : ℕ → Prop) (htop : Φ m)
    (hstep : ∀ i, 1 ≤ i → i ≤ m → Φ i → Φ (i - 1)) : ∀ i, i ≤ m → Φ i := by
  have key : ∀ j, j ≤ m → Φ (m - j) := by
    intro j
    induction j with
    | zero => exact fun _ => htop
    | succ j ihj =>
      intro hj
      have := hstep (m - j) (by omega) (by omega) (ihj (by omega))
      have h : m - (j + 1) = m - j - 1 := by omega
      rw [h]
      exact this
  intro i hi
  have := key (m - i) (by omega)
  have h : m - (m - i) = i := by omega
  rwa [h] at this

theorem coprime_five_of_le_two {n : ℕ} (h : n ≤ 2) (hpos : 0 < n) : Nat.Coprime 5 n := by
  interval_cases n <;> norm_num

theorem coprime_self_add_one (Q : ℕ) : Nat.Coprime Q (Q + 1) :=
  Nat.coprime_self_add_right.2 (Nat.coprime_one_right Q)

theorem coprime_sub_one {Q : ℕ} (hQ : 1 ≤ Q) : Nat.Coprime Q (Q - 1) :=
  (Nat.coprime_self_sub_right hQ).2 (Nat.coprime_one_right Q)

theorem core_key {M g d K X Y : ℕ} (hK : 0 < K) (E1 : M * g = K * X) (E2 : M * d = K * Y) :
    X * d = Y * g := by
  apply Nat.eq_of_mul_eq_mul_left hK
  calc K * (X * d) = (K * X) * d := by ring
    _ = (M * g) * d := by rw [E1]
    _ = (M * d) * g := by ring
    _ = (K * Y) * g := by rw [E2]
    _ = K * (Y * g) := by ring

theorem div_two_xor (a b : ℕ) : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_div_two, Nat.testBit_xor]

theorem div_two_xor' (m a : ℕ) : (2 * m ^^^ a) / 2 = m ^^^ a / 2 := by
  have := Nat.shiftRight_xor_distrib (a := 2 * m) (b := a) (i := 1)
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one] at this
  rw [this, Nat.mul_div_cancel_left _ (by decide)]

theorem dvd_mul_div_of_dvd {a P d : ℕ} (h : d ∣ P) : a ∣ a * P / d := by
  rw [Nat.mul_div_assoc a h]
  exact dvd_mul_right a _

theorem dvd_nine {r : ℕ} (h : r ∣ 9) : r = 1 ∨ r = 3 ∨ r = 9 := by
  have hle : r ≤ 9 := Nat.le_of_dvd (by norm_num) h
  interval_cases r <;> simp_all

theorem dvd_of_lcm {a b c n : ℕ} (h : Nat.lcm a b = c) (ha : a ∣ n) (hb : b ∣ n) : c ∣ n := by
  rw [← h]
  exact Nat.lcm_dvd ha hb

theorem dvd_sixteen {k : ℕ} (h : k ∣ 16) : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16 := by
  have hk : k ≤ 16 := Nat.le_of_dvd (by norm_num) h
  interval_cases k <;> omega

theorem dvd_two_cases {n : ℕ} (h : n ∣ 2) : n = 1 ∨ n = 2 :=
  (Nat.dvd_prime Nat.prime_two).1 h

theorem dvd_two_of_SL {l r : ℕ} (hl : l ∣ r) (hv : l ∣ r + 2) : l ∣ 2 :=
  (Nat.dvd_add_right hl).mp hv

theorem ea_add_eq_xor : ∀ x y : ℕ, x &&& y = 0 → x + y = x ^^^ y := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y h
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have h2 : x / 2 &&& y / 2 = 0 := by rw [← Nat.and_div_two, h]
      have hm : x % 2 &&& y % 2 = 0 := by
        have := congrArg (· % 2 ^ 1) h
        simp only [Nat.and_mod_two_pow, Nat.zero_mod] at this
        simpa using this
      have e1 := ih (x / 2) (Nat.div_lt_self hx (by norm_num)) (y / 2) h2
      have ex : x ^^^ y = 2 * ((x ^^^ y) / 2) + (x ^^^ y) % 2 := (Nat.div_add_mod _ 2).symm
      have hxm : (x ^^^ y) % 2 = x % 2 + y % 2 := by
        have e2 := Nat.xor_mod_two_pow (a := x) (b := y) (n := 1)
        simp only [pow_one] at e2
        rw [e2]
        rcases Nat.mod_two_eq_zero_or_one x with a | a <;>
          rcases Nat.mod_two_eq_zero_or_one y with b | b <;> rw [a, b] at hm ⊢
        · rfl
        · rfl
        · rfl
        · exact absurd hm (by decide)
      rw [ex, Nat.xor_div_two, ← e1, hxm]
      omega

theorem eq_of_dvd_432 {n : ℕ} (hdvd : n ∣ 432) (hmod : n % 13 = 1) :
    n = 1 ∨ n = 27 ∨ n = 144 := by
  have hmem : n ∈ Nat.divisors 432 := Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
  have key : ∀ m ∈ Nat.divisors 432, m % 13 = 1 → m = 1 ∨ m = 27 ∨ m = 144 := by decide
  exact key n hmem hmod

theorem eq_of_dvd_add_sub {r i i' : ℕ} (hi : i < r) (hi' : i' < r) (h : r ∣ i + (r - i')) :
    i = i' := by
  obtain ⟨k, hk⟩ := h
  have h1 : r * k < r * 2 := by omega
  have h2 : k < 2 := Nat.lt_of_mul_lt_mul_left h1
  have h3 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have : k = 1 := by omega
  subst this
  omega

theorem eq_of_dvd_eight {n : ℕ} (h : n ∣ 8) : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  have hle : n ≤ 8 := Nat.le_of_dvd (by norm_num) h
  interval_cases n <;> first | omega

theorem eq_of_dvd_six {k : ℕ} (hk : k ∣ 6) : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6 :=
  (by decide : ∀ k, k ≤ 6 → k ∣ 6 → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) k
    (Nat.le_of_dvd (by norm_num) hk) hk

theorem eq_of_mul_eq_of_le {a b c d : ℕ} (hac : a ≤ c) (hbd : b ≤ d) (hc : 0 < c) (hd : 0 < d)
    (h : a * b = c * d) : a = c ∧ b = d := by
  have hab : a * b ≤ a * d := Nat.mul_le_mul_left a hbd
  have hcd : a * d ≤ c * d := Nat.mul_le_mul_right d hac
  have hac' : a = c := by
    by_contra hne
    have hlt : a < c := lt_of_le_of_ne hac hne
    have : a * d < c * d := Nat.mul_lt_mul_of_pos_right hlt hd
    omega
  subst hac'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hc h⟩

theorem eq_of_mul_pred_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (h : m * (m - 1) = k * (k - 1)) :
    m = k := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at h
  rcases lt_trichotomy a b with hab | rfl | hab
  · nlinarith
  · rfl
  · nlinarith

theorem eq_one_of_mul_eq_three {a b : ℕ} (h : a * b = 3) (hb : b ≠ 1) : a = 1 := by
  rcases (Nat.dvd_prime Nat.prime_three).mp (Dvd.intro_left a h) with h1 | h1
  · exact absurd h1 hb
  · rw [h1] at h
    omega

theorem eq_three_of_dvd_six {r : ℕ} (h6 : r ∣ 6) (h2 : ¬ 2 ∣ r) (h1 : r ≠ 1) : r = 3 := by
  have hr : r ≤ 6 := Nat.le_of_dvd (by norm_num) h6
  interval_cases r <;> simp_all

theorem exists_max_aux {P : ℕ → Prop} (h0 : P 0) : ∀ n, ¬ P n → ∃ k, P k ∧ ¬ P (k + 1)
  | 0, h => absurd h0 h
  | n + 1, h => by
    by_cases hn : P n
    · exact ⟨n, hn, h⟩
    · exact exists_max_aux h0 n hn

theorem f1_xor_lt {x y : ℕ} (hx : x < 512) (hy : y < 512) : x ^^^ y < 512 :=
  Nat.xor_lt_two_pow (n := 9) hx hy

theorem gcd_three_eq_one {m : ℕ} (h : m % 3 ≠ 0) : Nat.gcd 3 m = 1 :=
  (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd => h (Nat.mod_eq_zero_of_dvd hd)

theorem gcd_three_le (n : ℕ) : Nat.gcd 3 n ≤ 3 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 3 n)

theorem gcd_three_pos (n : ℕ) : 0 < Nat.gcd 3 n := Nat.gcd_pos_of_pos_left n (by norm_num)

theorem idx_mod {S b p : ℕ} (hp : p < S) : (b * S + p) % S = p := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

theorem inc_of_succ {f : Nat → Nat} {m : Nat} (h : ∀ i, i + 1 < m → f i < f (i + 1)) :
    ∀ i j, i < j → j < m → f i < f j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
    · exact (ih hij (by omega)).trans (h j hj)
    · exact h i hj

theorem inj_of_sort {cnt : ℕ} {T S SI : ℕ → ℕ}
    (hS : ∀ i < cnt, S i < cnt ∧ SI (S i) = i ∧ (i + 1 < cnt → T (S i) < T (S (i + 1)))) :
    ∀ a < cnt, ∀ b < cnt, T a = T b → a = b := by
  have hmono : ∀ i j, i < j → j < cnt → T (S i) < T (S j) := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact lt_trans (ih h (by omega)) ((hS j (by omega)).2.2 hj)
      · subst h
        exact (hS i (by omega)).2.2 hj
  have hsurj : ∀ a < cnt, ∃ i < cnt, S i = a := by
    classical
    have himg : (Finset.range cnt).image S = Finset.range cnt := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_range.2 (hS i (Finset.mem_range.1 hi)).1
      · rw [Finset.card_image_of_injOn]
        intro i hi j hj e
        have h1 := (hS i (Finset.mem_range.1 hi)).2.1
        have h2 := (hS j (Finset.mem_range.1 hj)).2.1
        rw [← h1, ← h2]
        exact congrArg SI e
    intro a ha
    have : a ∈ (Finset.range cnt).image S := by rw [himg]; exact Finset.mem_range.2 ha
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 this
    exact ⟨i, Finset.mem_range.1 hi, e⟩
  intro a ha b hb e
  obtain ⟨i, hi, rfl⟩ := hsurj a ha
  obtain ⟨j, hj, rfl⟩ := hsurj b hb
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd e (Nat.ne_of_lt (hmono i j h hj))
  · rw [h]
  · exact absurd e.symm (Nat.ne_of_lt (hmono j i h hi))

theorem inj_of_surj {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < n) (hs : ∀ j < n, ∃ i < n, f i = j) :
    ∀ i < n, ∀ i' < n, f i = f i' → i = i' := by
  intro i hi i' hi' e
  have := Finset.injOn_of_surjOn_of_card_le f (s := Finset.range n) (t := Finset.range n)
    (fun x hx => by simpa using hf x (by simpa using hx))
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hs y (by simpa using hy)
      exact ⟨x, by simpa using hx, rfl⟩) le_rfl
  exact this (by simpa using hi) (by simpa using hi') e

theorem key_min_of_order {n : Nat} {key σ : Nat → Nat} (h0 : 0 < n → σ 0 < n)
    (h : ∀ i, i + 1 < n → σ (i + 1) < n ∧ key (σ i) < key (σ (i + 1))) :
    ∀ k < n, key (σ 0) ≤ key k := by
  have hlt : ∀ i < n, σ i < n := by
    intro i hi
    rcases i with _ | i
    · exact h0 (by omega)
    · exact (h i hi).1
  have hmono : ∀ i j, i < j → j < n → key (σ i) < key (σ j) := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h' | rfl
      · exact lt_trans (ih h' (by omega)) (h j hj).2
      · exact (h i hj).2
  have hinj : ∀ i < n, ∀ j < n, σ i = σ j → i = j := by
    intro i hi j hj e
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · have := hmono i j h' hj; rw [e] at this; exact lt_irrefl _ this
    · have := hmono j i h' hi; rw [e] at this; exact lt_irrefl _ this
  let f : Fin n → Fin n := fun i => ⟨σ i, hlt i i.2⟩
  have hf : Function.Injective f := fun i j e => Fin.ext (hinj i i.2 j j.2 (congrArg Fin.val e))
  intro k hk
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hf) ⟨k, hk⟩
  have ei : σ i = k := congrArg Fin.val hi
  rw [← ei]
  rcases Nat.eq_zero_or_pos i.val with h' | h'
  · have e0 : i = ⟨0, by omega⟩ := Fin.ext h'
    rw [e0]
  · exact (hmono 0 i h' i.2).le

theorem land1023_lt (c : ℕ) : Nat.land c 1023 < 1024 :=
  Nat.lt_succ_of_le Nat.and_le_right

theorem land255_lt (x : ℕ) : Nat.land x 255 < 256 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

theorem land7_lt (a : ℕ) : Nat.land a 7 < 8 :=
  Nat.lt_succ_of_le (Nat.and_le_right : a &&& 7 ≤ 7)

theorem land_255 (x : ℕ) : Nat.land x 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8

theorem land_65535 (x : ℕ) : Nat.land x 65535 = x % 65536 := by
  have h := Nat.and_two_pow_sub_one_eq_mod x 16
  norm_num at h
  exact h

theorem land_div_two (a b : ℕ) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.testBit_succ, Nat.testBit_and, Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]

theorem land_lt (x : ℕ) : Nat.land x 65535 < 65536 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)

theorem land_three (x : ℕ) : Nat.land x 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2

theorem le_four_of_dvd_eight {d : ℕ} (hd : d ∣ 8) (hne : d ≠ 8) : d ≤ 4 := by
  have hbound : d ≤ 8 := Nat.le_of_dvd (by norm_num) hd
  interval_cases d <;> omega

theorem le_tri (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by nlinarith)

theorem lor_shl_shr (a b k : ℕ) : (a ||| b <<< k) >>> k = (a >>> k) ||| b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  simp

theorem lor_zero' (f : ℕ) : Nat.lor f 0 = f := Nat.or_zero f

theorem lt_div_aux {X d k N : ℕ} (hd0 : 0 < d) (hdk : d ≤ k) (hX : k * (N + 1) ≤ X) :
    N < X / d := by
  have h1 : N + 1 ≤ X / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hX)
  have h2 : X / k ≤ X / d := Nat.div_le_div_left hdk hd0
  omega

theorem lt_two {b : ℕ} (h : b < 2) : b = 0 ∨ b = 1 := by omega

theorem mul_mod_two_eq (x n : ℕ) : x * (n % 2) = if n % 2 = 1 then x else 0 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem mul_pred_ne_three {k : ℕ} (h : k * (k - 1) = 3) : False := by
  have hk : k < 4 := by
    by_contra hk
    have : 4 * 3 ≤ k * (k - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  interval_cases k <;> simp at h

theorem mul_self_mod_three {r : ℕ} (hr : ¬ 3 ∣ r) : r * r % 3 = 1 := by
  have h : r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases h with h | h <;> simp [Nat.mul_mod, h]

theorem natRec_succ {z : ℕ} {s : ℕ → ℕ → ℕ} (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) z s (n + 1) = s n (Nat.rec (motive := fun _ => ℕ) z s n) := rfl

theorem nat_mul_self_sub_one (q : ℕ) (hq : 1 ≤ q) : q * q - 1 = (q - 1) * (q + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, show (m + 1) * (m + 1) = m * (m + 1 + 1) + 1 by ring,
    Nat.add_sub_cancel]

theorem ndiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl

theorem nmod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem not_three_dvd_mul {x y : ℕ} (hx : ¬ 3 ∣ x) (hy : ¬ 3 ∣ y) : ¬ 3 ∣ x * y := fun h =>
  ((Nat.Prime.dvd_mul Nat.prime_three).mp h).elim hx hy

theorem not_three_dvd_of_dvd_two {m : ℕ} (h : m ∣ 2) : ¬ 3 ∣ m := fun h3 => by
  have := h3.trans h
  norm_num at this

theorem nsub_one (N : ℕ) : Nat.sub N (nat_lit 1) = N - 1 := rfl

theorem pigeon {α : Type*} {x y w a b c s : α} (ha : a = x ∨ a = y ∨ a = w)
    (hb : b = x ∨ b = y ∨ b = w) (hc : c = x ∨ c = y ∨ c = w) (hs : s = x ∨ s = y ∨ s = w)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : s = a ∨ s = b ∨ s = c := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> simp_all

theorem pos_unique {n i j i' j' : ℕ} (hj : j < n) (hj' : j' < n)
    (h : n * i + j = n * i' + j') : i = i' ∧ j = j' := by
  have hn : 0 < n := by omega
  have h1 := congrArg (· / n) h
  have h2 := congrArg (· % n) h
  simp only [Nat.mul_add_div hn, Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj',
    Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h1 h2
  omega

theorem r_add (a b : ℕ) : Nat.add a b = a + b := rfl

theorem r_mul (a b : ℕ) : Nat.mul a b = a * b := rfl

theorem r_sub (a b : ℕ) : Nat.sub a b = a - b := rfl

theorem raw_lor (a b : ℕ) : Nat.lor a b = a ||| b := rfl

theorem rec_inv {β : Type} (P : β → Prop) (step : ℕ → (ℕ → β → β) → ℕ → β → β)
    (hstep : ∀ n (ih : ℕ → β → β), (∀ r q, P q → P (ih r q)) → ∀ r q, P q → P (step n ih r q)) :
    ∀ N r q, P q → P (Nat.rec (motive := fun _ => ℕ → β → β) (fun _ q => q) step N r q)
  | 0, _, _, h => h
  | N + 1, r, q, h => hstep N _ (rec_inv P step hstep N) r q h

public theorem section14_theorem_14_7_mod_eq_one_of_dvd_sub_one
    {p n : ℕ}
    (hp : 1 < p)
    (hn : 0 < n)
    (hdiv : p ∣ n - 1) :
    n % p = 1 := by
  have h1n : 1 ≡ n [MOD p] :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr hdiv
  have hn1 : n ≡ 1 [MOD p] := h1n.symm
  rw [Nat.ModEq] at hn1
  simpa [Nat.mod_eq_of_lt hp] using hn1

theorem six_le : 6 ≤ 16 := by norm_num

theorem six_le_tri {n : ℕ} (h : 3 ≤ n) : 6 ≤ n * (n + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  nlinarith

theorem six_ne_four_one (f : ℕ) : ((6 : ℕ), f) ≠ (4, 1) := fun h => by
  have := congrArg Prod.fst h
  norm_num at this

theorem sk_lt {SK SKI : Nat → Nat} {N : Nat}
    (h : ∀ j < N, SKI j < N ∧ SK (SKI j) = j) : ∀ j < N, SK j < N := by
  have hinj : Set.InjOn SKI (Finset.range N : Set Nat) := fun a ha b hb e => by
    rw [← (h a (by simpa using ha)).2, ← (h b (by simpa using hb)).2, e]
  have himg : (Finset.range N).image SKI = Finset.range N := Finset.eq_of_subset_of_card_le
    (fun y hy => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_range.2 (h a (by simpa using ha)).1)
    (by rw [Finset.card_image_of_injOn hinj])
  intro j hj
  have : j ∈ (Finset.range N).image SKI := by rw [himg]; simpa using hj
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 this
  rw [(h a (by simpa using ha)).2]
  simpa using ha

theorem sorted_inj {N : Nat} {σ f : Nat → Nat} (hs : ∀ i < N, σ i < N)
    (hlt : ∀ i, i + 1 < N → f (σ i) < f (σ (i + 1))) :
    ∀ a < N, ∀ b < N, f a = f b → a = b := by
  have mono : ∀ i j, i < j → j < N → f (σ i) < f (σ j) := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact lt_trans (ih h (by omega)) (hlt j hj)
      · subst h
        exact hlt i hj
  have sinj : ∀ i < N, ∀ j < N, f (σ i) = f (σ j) → i = j := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (ne_of_lt (mono i j h hj))
    · exact h
    · exact absurd e (ne_of_gt (mono j i h hi))
  have himg : (Finset.range N).image σ = Finset.range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (hs i (Finset.mem_range.1 hi))
    · rw [Finset.card_image_of_injOn]
      intro i hi j hj e
      exact sinj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) (by rw [e])
  have surj : ∀ a < N, ∃ i < N, σ i = a := by
    intro a ha
    have : a ∈ (Finset.range N).image σ := by rw [himg]; exact Finset.mem_range.2 ha
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 this
    exact ⟨i, Finset.mem_range.1 hi, e⟩
  intro a ha b hb e
  obtain ⟨i, hi, rfl⟩ := surj a ha
  obtain ⟨j, hj, rfl⟩ := surj b hb
  rw [sinj i hi j hj e]

theorem spG_or (a b s x y : ℕ) :
    Nat.lor (Nat.land (x ||| y) a) (Nat.shiftLeft (Nat.land (x ||| y) b) s) =
      Nat.lor (Nat.land x a) (Nat.shiftLeft (Nat.land x b) s) |||
        Nat.lor (Nat.land y a) (Nat.shiftLeft (Nat.land y b) s) := by
  apply Nat.eq_of_testBit_eq
  intro p
  change ((x ||| y) &&& a ||| ((x ||| y) &&& b) <<< s).testBit p =
    ((x &&& a ||| (x &&& b) <<< s) ||| (y &&& a ||| (y &&& b) <<< s)).testBit p
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
  cases x.testBit p <;> cases y.testBit p <;> cases a.testBit p <;> cases decide (p ≥ s) <;>
    cases x.testBit (p - s) <;> cases y.testBit (p - s) <;> cases b.testBit (p - s) <;> rfl

theorem strict_of_succ {N : ℕ} {L : ℕ → ℕ} (h : ∀ k, k + 1 < N → L k < L (k + 1)) :
    ∀ i j, i < j → j < N → L i < L j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h1 | rfl
    · exact lt_trans (ih h1 (by omega)) (h j hj)
    · exact h i hj

theorem surj_of_inj {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < n)
    (hi : ∀ i < n, ∀ i' < n, f i = f i' → i = i') : ∀ j < n, ∃ i < n, f i = j := by
  intro j hj
  have := Finset.surjOn_of_injOn_of_card_le f (s := Finset.range n) (t := Finset.range n)
    (fun x hx => by simpa using hf x (by simpa using hx))
    (fun x hx y hy e => hi x (by simpa using hx) y (by simpa using hy) e) le_rfl
    (by simpa using hj : j ∈ (Finset.range n : Set ℕ))
  obtain ⟨x, hx, e⟩ := this
  exact ⟨x, by simpa using hx, e⟩

theorem three_le_four : 3 ≤ 4 := by norm_num

theorem three_le_six : 3 ≤ 6 := by norm_num

theorem toNat_testBit_lt (x : ℕ) : (Nat.land x 1) < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)

theorem tri_ge_three {n : ℕ} (hn : 3 ≤ n) : 3 ≤ n * (n - 1) / 2 := by
  have h1 : 2 ≤ n - 1 := by omega
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  exact Nat.mul_le_mul hn h1

theorem two_le_mul_sub_one {n : ℕ} (h : 3 ≤ n) : 6 ≤ n * (n - 1) := by
  have := Nat.mul_le_mul h (show 2 ≤ n - 1 by omega)
  omega

theorem two_mul_choose (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)

theorem two_mul_le_of_dvd_ne {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) (hne : d ≠ n) : 2 * d ≤ n := by
  obtain ⟨m, rfl⟩ := hd
  rcases m with _ | _ | m
  · omega
  · simp at hne
  · nlinarith

theorem two_mul_le_of_dvd_of_lt {d N : ℕ} (hd : d ∣ N) (hlt : d < N) : 2 * d ≤ N := by
  obtain ⟨e, rfl⟩ := hd
  rcases e with _ | _ | e
  · omega
  · omega
  · nlinarith

theorem two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

theorem xor_cc (c X Y : ℕ) : X ^^^ Y = c ^^^ X ^^^ (c ^^^ Y) := by
  rw [Nat.xor_assoc c X, ← Nat.xor_assoc X c Y, Nat.xor_comm X c, Nat.xor_assoc c X Y,
    ← Nat.xor_assoc c c, Nat.xor_self, Nat.zero_xor]

theorem xor_lt {x y : ℕ} (hx : x < 4) (hy : y < 4) : x ^^^ y < 4 :=
  Nat.xor_lt_two_pow (n := 2) hx hy

theorem xor_lt4 {a b : ℕ} (ha : a < 4) (hb : b < 4) : Nat.xor a b < 4 :=
  Nat.xor_lt_two_pow (n := 2) ha hb

theorem xor_lt64 {a b : ℕ} (ha : a < 64) (hb : b < 64) : Nat.xor a b < 64 :=
  Nat.xor_lt_two_pow (n := 6) ha hb

theorem xor_lt_4096 {a b : ℕ} (ha : a < 4096) (hb : b < 4096) : a ^^^ b < 4096 :=
  Nat.xor_lt_two_pow (n := 12) ha hb

theorem xor_shiftRight (a b k : ℕ) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_shiftRight, Nat.testBit_xor]

theorem xor_xor_cancel (a b c : ℕ) : (a ^^^ b) ^^^ (a ^^^ c) = b ^^^ c := by
  rw [Nat.xor_assoc, ← Nat.xor_assoc b, Nat.xor_comm b a, Nat.xor_assoc a b c,
    ← Nat.xor_assoc a a, Nat.xor_self, Nat.zero_xor]

theorem xor_xor_left (x a b : ℕ) : x ^^^ (a ^^^ b) = (x ^^^ a) ^^^ b := (Nat.xor_assoc x a b).symm

section

theorem add_eq_or_of_land_eq_zero (a b : ℕ) (h : a &&& b = 0) : a + b = a ||| b := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
    have h' : a / 2 &&& b / 2 = 0 := by rw [← Nat.and_div_two, h]
    have ih := add_eq_or_of_land_eq_zero (a / 2) (b / 2) h'
    have h1 : (a ||| b) / 2 = a / 2 ||| b / 2 := Nat.or_div_two
    have h2 := @Nat.or_mod_two_eq_one a b
    have h3 : ¬ ((a &&& b) % 2 = 1) := by rw [h]; decide
    rw [Nat.and_mod_two_eq_one] at h3
    omega
termination_by a

theorem alt5_le8 : 5 ≤ 8 := by norm_num

theorem aux_isetg_land3 (h : ℕ) : Nat.land h 3 < 4 := by
  have h4 : Nat.land h 3 = h % 4 := Nat.and_two_pow_sub_one_eq_mod h 2
  omega

theorem aux_isetg_land31 (e : ℕ) : Nat.land e 31 = e % 32 := Nat.and_two_pow_sub_one_eq_mod e 5

theorem aux_isetg_shr (e : ℕ) : Nat.shiftRight e 5 = e / 32 := Nat.shiftRight_eq_div_pow e 5

theorem burnsideJ410_card_25 {c : ℕ} (h5 : 5 ∣ c) (h125 : c ∣ 125) (hne5 : c ≠ 5)
    (hne125 : c ≠ 125) : c = 25 := by
  obtain ⟨k, hk3, hk⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp
    (show c ∣ 5 ^ 3 by simpa using h125)
  interval_cases k
  · rw [hk] at h5; norm_num at h5
  · exact absurd (by simpa using hk) hne5
  · simpa using hk
  · exact absurd (by simpa using hk) hne125

theorem burnsideJ410_card_25' {c : ℕ} (h25 : 25 ∣ c) (h125 : c ∣ 125) (hne125 : c ≠ 125) :
    c = 25 := by
  obtain ⟨k, hk3, hk⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp
    (show c ∣ 5 ^ 3 by simpa using h125)
  interval_cases k
  · rw [hk] at h25; norm_num at h25
  · rw [hk] at h25; norm_num at h25
  · simpa using hk
  · exact absurd (by simpa using hk) hne125

theorem byte_toNat (w s : UInt64) :
    ((w >>> s) &&& 255).toNat = w.toNat >>> (s.toNat % 64) % 256 := by
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem cases_dvd_four {e : ℕ} (hd : e ∣ 4) : e = 1 ∨ e = 2 ∨ e = 4 := by
  have h : e ≤ 4 := Nat.le_of_dvd (by norm_num) hd
  interval_cases e
  · exact absurd hd (by norm_num)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact absurd hd (by norm_num)
  · exact Or.inr (Or.inr rfl)

theorem chunks2 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) : ∀ k < 2, P k := by
  intro k hk
  interval_cases k
  exacts [h0, h1]

lemma dvd_div_of_cop {a N g : ℕ} (hg : g ∣ N) (hcop : Nat.Coprime a g)
    (ha : a ∣ N) : a ∣ N / g := by
  have h : N = N / g * g := (Nat.div_mul_cancel hg).symm
  rw [h] at ha
  exact hcop.dvd_of_dvd_mul_right ha

lemma dvd_four_of_dvd_twelve {b : ℕ} (h : b ∣ 12) (h3 : ¬ 3 ∣ b) :
    b ∣ 4 := by
  have hb : b ≤ 12 := Nat.le_of_dvd (by norm_num) h
  interval_cases b <;> first
    | (exfalso; norm_num at h3; done)
    | (exfalso; norm_num at h; done)
    | norm_num

theorem dvd_of_mul_dvd_mul_left' {m n d : ℕ} (hn : 0 < n) (h : m * n ∣ n * d) : m ∣ d := by
  rw [mul_comm m n] at h
  exact Nat.dvd_of_mul_dvd_mul_left hn h

lemma dvd_six_of_dvd_twelve {b : ℕ} (h : b ∣ 12) (h4 : ¬ 4 ∣ b) :
    b ∣ 6 := by
  have hb : b ≤ 12 := Nat.le_of_dvd (by norm_num) h
  interval_cases b <;> first
    | (exfalso; norm_num at h4; done)
    | (exfalso; norm_num at h; done)
    | norm_num

theorem e16_tags_mul_pred_two {m : ℕ} (hm : 2 ≤ m) : 2 ≤ m * (m - 1) := by
  have h1 : 1 ≤ m - 1 := by omega
  calc (2 : ℕ) = 2 * 1 := rfl
    _ ≤ m * (m - 1) := Nat.mul_le_mul hm h1

lemma eq_of_digits {x y : ℕ} (hx : x < 64) (hy : y < 64)
    (h0 : x % 8 = y % 8) (h1 : x / 8 % 8 = y / 8 % 8) : x = y := by
  have hxdiv : x / 8 % 8 = x / 8 := Nat.mod_eq_of_lt (by omega)
  have hydiv : y / 8 % 8 = y / 8 := Nat.mod_eq_of_lt (by omega)
  rw [hxdiv] at h1
  rw [hydiv] at h1
  calc x = x % 8 + 8 * (x / 8) := (Nat.mod_add_div x 8).symm
    _ = y % 8 + 8 * (y / 8) := by rw [h0, h1]
    _ = y := Nat.mod_add_div y 8

theorem eq_of_mul_eq_of_index_eq {i j d e K : ℕ} (hi : 0 < i)
    (h1 : i * d = K) (h2 : j * e = K) (hij : i = j) : d = e := by
  have h : i * d = i * e := by
    calc i * d = K := h1
      _ = j * e := h2.symm
      _ = i * e := by rw [hij]
  exact Nat.mul_left_cancel hi h

theorem eq_or_eq_of_pair {α : Type*} {a b x y z : α} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hz : z = a ∨ z = b) (hxy : x ≠ y) : z = x ∨ z = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp_all

theorem exists_mul_mod_nine_eq_three {r : ℕ} (hr0 : r % 9 ≠ 0) :
    ∃ e : ℕ, r * e % 9 = 3 := by
  have key : ∀ s : Fin 9, s.val ≠ 0 → ∃ e : Fin 9, s.val * e.val % 9 = 3 := by decide
  obtain ⟨e, he⟩ := key ⟨r % 9, Nat.mod_lt _ (by norm_num)⟩ hr0
  refine ⟨e.val, ?_⟩
  rw [Nat.mul_mod, Nat.mod_eq_of_lt e.isLt]
  exact he

theorem forall_lt_12 {p : ℕ → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4)
    (h5 : p 5) (h6 : p 6) (h7 : p 7) (h8 : p 8) (h9 : p 9) (h10 : p 10) (h11 : p 11) :
    ∀ c < 12, p c := by
  intro c hc
  interval_cases c <;> assumption

lemma frame_dim {ν r : ℕ} (h : ν * (ν - 1) = r * (r + 1)) (hν : 3 ≤ ν) :
    ν = r + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  have hm : m = r := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  omega

lemma fzrAux_num_eq {n : ℕ} (hn : n < 64) : n % 8 + 8 * (n / 8 % 8) = n := by
  have h : n / 8 % 8 = n / 8 := Nat.mod_eq_of_lt (by omega)
  rw [h, Nat.mod_add_div]

theorem gcd_three_add_one {m : ℕ} (hm : m % 3 = 1) :
    Nat.gcd 3 (m + 1) = 1 := by
  have h1 : (m + 1) % 3 = 2 := by omega
  rw [← Nat.coprime_iff_gcd_eq_one, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro hd
  have h0 : (m + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
  omega

theorem gcd_three_sub_one {m : ℕ} (hm : m % 3 = 2) :
    Nat.gcd 3 (m - 1) = 1 := by
  have h1 : (m - 1) % 3 = 1 := by omega
  rw [← Nat.coprime_iff_gcd_eq_one, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro hd
  have h0 : (m - 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
  omega

theorem getElem!_append_left (a b : ByteArray) {i : ℕ} (hi : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have h : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (a ++ b) i h, getElem!_pos a i hi]
  exact ByteArray.getElem_append_left hi

theorem getElem!_append_right (a b : ByteArray) {i : ℕ} (hi : a.size ≤ i)
    (hi' : i < a.size + b.size) : (a ++ b)[i]! = b[i - a.size]! := by
  have h : i < (a ++ b).size := by rw [ByteArray.size_append]; exact hi'
  rw [getElem!_pos (a ++ b) i h, getElem!_pos b (i - a.size) (by omega)]
  exact ByteArray.getElem_append_right hi

theorem getElem!_push4_lt (b : ByteArray) (a₀ a₁ a₂ a₃ : UInt8) {i : ℕ}
    (hi : i < b.size) : ((((b.push a₀).push a₁).push a₂).push a₃)[i]! = b[i]! := by
  rw [ByteArray.getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
    ByteArray.getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
    ByteArray.getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
    ByteArray.getElem!_push_lt _ _ _ hi]

lemma ggJSa1_arith {f f₀ N : ℕ} (hf : f = 2 * f₀) (hf₀ : 0 < f₀)
    (h : f * N = f₀ * N) : N = 0 := by
  have h1 : f₀ * N = 0 := by
    have h2 : f₀ * N + f₀ * N = f₀ * N + 0 := by
      rw [← two_mul, ← mul_assoc, add_zero, ← hf]
      exact h
    exact Nat.add_left_cancel h2
  rcases Nat.mul_eq_zero.mp h1 with h' | h'
  · exact absurd h' (Nat.ne_of_gt hf₀)
  · exact h'

lemma ggQ2s08_tri (m : ℕ) : m + m * (m - 1) / 2 = (m + 1) * m / 2 := by
  have h1 : m * (m - 1) / 2 = m.choose 2 := (Nat.choose_two_right m).symm
  have h2 : (m + 1) * m / 2 = (m + 1).choose 2 := by
    rw [Nat.choose_two_right (m + 1)]
    simp
  rw [h1, h2, Nat.choose_succ_succ m 1, Nat.choose_one_right m]

theorem hq_coprime_nonsplit_order (q : ℕ) (hq : 1 ≤ q) :
    Nat.Coprime q ((q + 1) / Nat.gcd (q - 1) 2) := by
  apply ((Nat.coprime_self_add_right).mpr (Nat.coprime_one_right q)).coprime_dvd_right
  apply Nat.div_dvd_of_dvd
  convert Nat.dvd_add (Nat.gcd_dvd_left (q - 1) 2)
    (Nat.gcd_dvd_right (q - 1) 2) using 1
  omega

theorem hq_coprime_split_order (q : ℕ) (hq : 1 ≤ q) :
    Nat.Coprime q ((q - 1) / Nat.gcd (q - 1) 2) := by
  apply ((Nat.coprime_self_sub_right hq).mpr (Nat.coprime_one_right q)).coprime_dvd_right
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (q - 1) 2)

theorem k1Core_not_three_dvd {n : ℕ} (hn : Nat.Coprime n 6) : ¬ 3 ∣ n :=
  (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
    (Nat.Coprime.coprime_dvd_right (by norm_num) hn).symm

lemma k330c_psu_qres {Q : ℕ}
    (hQ7 : ¬ 7 ∣ Q ∧ ¬ 7 ∣ Q - 1 ∧ ¬ 7 ∣ Q + 1) :
    Q % 7 = 2 ∨ Q % 7 = 3 ∨ Q % 7 = 4 ∨ Q % 7 = 5 := by
  have hlt : Q % 7 < 7 := Nat.mod_lt Q (by norm_num)
  have h0 : Q % 7 ≠ 0 := fun h => hQ7.1 (Nat.dvd_of_mod_eq_zero h)
  have h1 : Q % 7 ≠ 1 := by
    intro h
    apply hQ7.2.1
    have hQeq : 7 * (Q / 7) + Q % 7 = Q := Nat.div_add_mod Q 7
    rw [h] at hQeq
    exact ⟨Q / 7, by omega⟩
  have h6 : Q % 7 ≠ 6 := by
    intro h
    apply hQ7.2.2
    have hQeq : 7 * (Q / 7) + Q % 7 = Q := Nat.div_add_mod Q 7
    rw [h] at hQeq
    exact ⟨Q / 7 + 1, by omega⟩
  omega

theorem k330c_three_dvd_add_one {q : ℕ} (h : q % 3 = 2) : 3 ∣ q + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]

theorem k335vev_three_dvd_sub {q : ℕ} (hq : 1 ≤ q) (h : q % 3 = 1) : 3 ∣ q - 1 := by
  have hme : q ≡ 1 [MOD 3] := by
    show q % 3 = 1 % 3
    rw [h, Nat.mod_eq_of_lt (by norm_num : 1 < 3)]
  exact (Nat.modEq_iff_dvd' hq).mp hme.symm

lemma l05nOB_exp (m : ℕ) (hm : 3 ≤ m) :
    (m - 1) * (m - 2) / 2 = (m - 2) * (m - 3) / 2 + (m - 2) := by
  have h1 : (m - 1).choose 2 = (m - 1) * (m - 2) / 2 := by
    rw [Nat.choose_two_right, show m - 1 - 1 = m - 2 by omega]
  have h2 : (m - 2).choose 2 = (m - 2) * (m - 3) / 2 := by
    rw [Nat.choose_two_right, show m - 2 - 1 = m - 3 by omega]
  have hkey : (m - 1).choose 2 = (m - 2).choose 2 + (m - 2) := by
    have h := Nat.choose_succ_succ (m - 2) 1
    have e : m - 2 + 1 = m - 1 := by omega
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd] at h
    rw [e, Nat.choose_one_right] at h
    rw [h]
    exact Nat.add_comm _ _
  rw [← h1, ← h2, hkey]

theorem land_ones (x k : ℕ) : Nat.land x (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k

theorem land_pred_two_mul (y : Nat) (hy : y ≠ 0) :
    (2 * y) &&& (2 * y - 1) = 2 * (y &&& (y - 1)) := by
  have e : 2 * y - 1 = 2 * (y - 1) + 1 := by omega
  rw [e]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases i with
  | zero => simp [Nat.testBit_zero, Nat.mul_mod_right]
  | succ i =>
    have h1 : 2 * y / 2 = y := by omega
    have h2 : (2 * (y - 1) + 1) / 2 = y - 1 := by omega
    have h3 : 2 * (y &&& (y - 1)) / 2 = (y &&& (y - 1)) := by omega
    simp only [Nat.testBit_succ, h1, h2, h3, Nat.testBit_and]

theorem le_four_d4 {n f : ℕ} (hf : 1 ≤ f) (hN : f * (n * (n + 1) / 2) = 12) : n ≤ 4 := by
  by_contra hlt
  push Not at hlt
  have h15 : 15 ≤ n * (n + 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by nlinarith)
  have := Nat.le_mul_of_pos_left (n * (n + 1) / 2) hf
  omega

theorem le_lor_right (a b : ℕ) : b ≤ a ||| b := by
  rw [Nat.or_comm]
  exact Nat.left_le_or

lemma le_mul_right_of_one_le {N f : ℕ} (hf : 1 ≤ f) : N ≤ N * f := by
  calc N = N * 1 := (mul_one N).symm
    _ ≤ N * f := Nat.mul_le_mul (le_refl N) hf

theorem le_of_inj' {m n : Nat} {f : Nat → Nat} (hf : ∀ k < m, f k < n)
    (hinj : ∀ i < m, ∀ j < m, f i = f j → i = j) : m ≤ n := by
  have h := Finset.card_le_card_of_injOn f (s := Finset.range m) (t := Finset.range n)
    (by
      intro a ha
      have ha' : a < m := by simpa using ha
      simpa using hf a ha')
    (by
      intro a ha b hb e
      exact hinj a (by simpa using ha) b (by simpa using hb) e)
  simpa using h

theorem lp_shr_xor (a b : ℕ) : (a ^^^ b) >>> 1 = (a >>> 1) ^^^ (b >>> 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_shiftRight, Nat.testBit_xor]

lemma ltrv4d1_mul_eq_self {k n : ℕ} (hn : 1 ≤ n) (h : k * n = n) : k = 1 := by
  have h' : k * n = 1 * n := by rw [one_mul]; exact h
  exact Nat.mul_right_cancel (by omega) h'

lemma mod_three_cases {j : ℕ} (hj : ¬ 3 ∣ j) : j % 3 = 1 ∨ j % 3 = 2 := by
  have hlt : j % 3 < 3 := Nat.mod_lt j (by norm_num)
  have hne : j % 3 ≠ 0 := fun h => hj (Nat.dvd_of_mod_eq_zero h)
  omega

lemma mod_three_eq_two_of_dvd_add_one {q : ℕ} (h : 3 ∣ q + 1) : q % 3 = 2 := by
  obtain ⟨k, hk⟩ := h
  omega

theorem mono_cube (s a : ℕ) (h : s ≤ a) :
    (s + 1) * (s * (s + 2)) ≤ (a + 1) * (a * (a + 2)) :=
  Nat.mul_le_mul (by omega) (Nat.mul_le_mul h (by omega))

lemma mul_succ_injective : Function.Injective (fun n : ℕ => n * (n + 1)) := by
  have hmono : StrictMono (fun n : ℕ => n * (n + 1)) := by
    intro a b hab
    calc a * (a + 1) < (a + 1) * (a + 1) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self a) (Nat.succ_pos a)
      _ ≤ b * (b + 1) := Nat.mul_le_mul (by omega) (by omega)
  exact hmono.injective

theorem not_dvd_of_dvd_four {p n : ℕ} (hp5 : 5 ≤ p) (h : n ∣ 4) : ¬ p ∣ n := by
  intro hpn
  have := Nat.le_of_dvd (by norm_num : 0 < 4) (hpn.trans h)
  omega

theorem not_dvd_of_dvd_two' {p n : ℕ} (hp5 : 5 ≤ p) (h : n ∣ 2) : ¬ p ∣ n := by
  intro hpn
  have := Nat.le_of_dvd (by norm_num : 0 < 2) (hpn.trans h)
  omega

theorem not_three_dvd_add_one_of_mod_eq_one {q : ℕ} (h : q % 3 = 1) : ¬ 3 ∣ q + 1 := by
  intro hd
  have h0 : (q + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  omega

theorem not_three_dvd_gcd_four (x : ℕ) : ¬ 3 ∣ Nat.gcd 4 x := fun h =>
  absurd (h.trans (Nat.gcd_dvd_left 4 x)) (by norm_num)

theorem not_three_dvd_gcd_two (q : ℕ) : ¬ 3 ∣ Nat.gcd 2 q := by
  intro hd
  have h3 : 3 ∣ 2 := hd.trans (Nat.gcd_dvd_left 2 q)
  omega

theorem not_three_dvd_sub_one_of_mod_eq_two {q : ℕ} (h : q % 3 = 2) : ¬ 3 ∣ q - 1 := by
  intro hd
  have h0 : (q - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  omega

theorem one_le_choose_two {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ n * (n - 1) / 2 := by
  have h : 2 ≤ n * (n - 1) :=
    (show 2 * 1 ≤ n * (n - 1) from Nat.mul_le_mul hn (by omega))
  omega

theorem one_le_mul_of_one_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b :=
  Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.mp ha) (Nat.one_le_iff_ne_zero.mp hb))

theorem opShl6 (b : ℕ) : Nat.shiftLeft b 6 = 64 * b := by
  change b <<< 6 = _
  rw [Nat.shiftLeft_eq]; omega

theorem s16h_three_dvd_div_of_coprime {N g : ℕ} (hgN : g ∣ N) (h3N : 3 ∣ N)
    (hc : Nat.Coprime 3 g) : 3 ∣ N / g :=
  Nat.dvd_div_of_mul_dvd (Nat.Coprime.mul_dvd_of_dvd_of_dvd hc.symm hgN h3N)

theorem s16t3_alt_four_mul_div_add_mod (n : ℕ) :
    4 * (n / 4) + n % 4 = n :=
  Nat.div_add_mod n 4

theorem s16t_mul_eq_two {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (h : r * s = 2) :
    (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1) := by
  have hr2 : r ≤ 2 := by nlinarith
  have hs2 : s ≤ 2 := by nlinarith
  interval_cases r <;> interval_cases s <;> omega

theorem shift6_add (h l : ℕ) : Nat.add (Nat.shiftLeft h 6) l = 64 * h + l := by
  change h <<< 6 + l = _
  rw [Nat.shiftLeft_eq]
  ring

theorem shlOne (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := Nat.one_shiftLeft k

theorem split_bytes (v : Nat) :
    v = (v &&& 255) ^^^ ((((v >>> 8) &&& 255) <<< 8) ^^^ ((v >>> 16) <<< 16)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have e255 : (255 : Nat) = 2 ^ 8 - 1 := rfl
  rw [e255, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h1 : j < 8
  · have a1 : ¬ 8 ≤ j := by omega
    have a2 : ¬ 16 ≤ j := by omega
    simp [h1, a1, a2]
  · by_cases h2 : j < 16
    · have a1 : 8 ≤ j := by omega
      have a2 : j - 8 < 8 := by omega
      have a3 : ¬ 16 ≤ j := by omega
      have e : 8 + (j - 8) = j := by omega
      simp [h1, a1, a2, a3, e]
    · have a1 : 8 ≤ j := by omega
      have a2 : ¬ j - 8 < 8 := by omega
      have a3 : 16 ≤ j := by omega
      have e : 16 + (j - 16) = j := by omega
      simp [h1, a1, a2, a3, e]

theorem spread_and_seven {a : Nat} (ha : a < 8) : a &&& 7 = a := by
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt ha

lemma three_dvd_of_coprime {m d N : ℕ} (h : m * d = N) (hN : 3 ∣ N)
    (hd : ¬ 3 ∣ d) : 3 ∣ m := by
  rw [← h] at hN
  exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hd).dvd_of_dvd_mul_right hN

lemma three_dvd_sub_one_of_mod_one {a : ℕ} (ha : a % 3 = 1) : 3 ∣ a - 1 := by
  have h1 : 1 ≤ a := by omega
  have h : a ≡ 1 [MOD 3] := by
    rw [Nat.ModEq]
    rw [ha]
  exact (Nat.modEq_iff_dvd' h1).mp h.symm

theorem tri_ge' {n : ℕ} (hn : 2 ≤ n) : n - 1 ≤ n * (n - 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.le_div_iff_mul_le (by norm_num)]
  nlinarith

theorem two_mul_lt_of_lt_half {n i : ℕ} (h : i < (n + 1) / 2) : 2 * i < n := by omega

theorem uc22s218_u4_div_le_two {e : ℕ} (he : e ≠ 1) : 4 / e ≤ 2 := by
  rcases Nat.eq_zero_or_pos e with rfl | hepos
  · simp
  · have h2 : 2 ≤ e := by omega
    have h : 4 / e ≤ 4 / 2 := Nat.div_le_div_left h2 (by norm_num)
    omega

theorem uni_choose_two_ge {d : ℕ} (hd : 6 ≤ d) : 15 ≤ d * (d - 1) / 2 :=
  (Nat.le_div_iff_mul_le (by norm_num)).2 (by
    have h := Nat.mul_le_mul hd (show 5 ≤ d - 1 by omega)
    omega)

theorem xor_and_distrib (a b m : ℕ) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> cases m.testBit j <;> rfl

theorem xor_linear (x y c : ℕ) : x ^^^ y ^^^ c ^^^ c = (x ^^^ c) ^^^ (y ^^^ c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> cases c.testBit i <;> rfl

theorem xor_lt2 {a c : ℕ} (ha : a < 2) (hc : c < 2) : a ^^^ c < 2 :=
  Nat.xor_lt_two_pow (n := 1) ha hc

theorem xor_lt8 {a b : ℕ} (ha : a < 8) (hb : b < 8) : a ^^^ b < 8 :=
  Nat.xor_lt_two_pow (n := 3) ha hb

end

end CFSG

end

namespace CFSG.KS.LyOm.SB6

public theorem _root_.CFSG.KS.Fi24Pc.land_20 (e : ℕ) : Nat.land e 1048575 = e % 2 ^ 20 := by
  change e &&& 1048575 = _
  have : (1048575 : ℕ) = 2 ^ 20 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

end CFSG.KS.LyOm.SB6

namespace CFSG.KS.LyOm.SB6

public theorem _root_.CFSG.KS.Fi24Pc.shr_20 (e : ℕ) : Nat.shiftRight e 20 = e / 2 ^ 20 := by
  change e >>> 20 = _
  rw [Nat.shiftRight_eq_div_pow]

end CFSG.KS.LyOm.SB6

namespace CFSG.KS.HNLocal.RowPf

public theorem _root_.CFSG.KS.SporSch.HNXP.spread_xor_split {A B a b w : Nat} (hA : A < 2 ^ w) (hB : B < 2 ^ w) :
    (A + a * 2 ^ w) ^^^ (B + b * 2 ^ w) = (A ^^^ B) + (a ^^^ b) * 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro n
  have hAB : A ^^^ B < 2 ^ w := Nat.xor_lt_two_pow hA hB
  rw [Nat.add_comm A, Nat.add_comm B, Nat.add_comm (A ^^^ B), Nat.mul_comm a, Nat.mul_comm b,
    Nat.mul_comm (a ^^^ b), Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hA,
    Nat.testBit_two_pow_mul_add _ hB, Nat.testBit_two_pow_mul_add _ hAB]
  split <;> simp [Nat.testBit_xor]

end CFSG.KS.HNLocal.RowPf

namespace CFSG.KS.HNLocal.RowPf

public theorem or_split {A B a b w : Nat} (hA : A < 2 ^ w) (hB : B < 2 ^ w) :
    (A + a * 2 ^ w) ||| (B + b * 2 ^ w) = (A ||| B) + (a ||| b) * 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro n
  have hAB : A ||| B < 2 ^ w := Nat.or_lt_two_pow hA hB
  rw [Nat.add_comm A, Nat.add_comm B, Nat.add_comm (A ||| B), Nat.mul_comm a, Nat.mul_comm b,
    Nat.mul_comm (a ||| b), Nat.testBit_or, Nat.testBit_two_pow_mul_add _ hA,
    Nat.testBit_two_pow_mul_add _ hB, Nat.testBit_two_pow_mul_add _ hAB]
  split <;> simp [Nat.testBit_or]

end CFSG.KS.HNLocal.RowPf

namespace CFSG.KS.HNLocal.RowPf

public theorem and_split {A B a b w : Nat} (hA : A < 2 ^ w) (hB : B < 2 ^ w) :
    (A + a * 2 ^ w) &&& (B + b * 2 ^ w) = (A &&& B) + (a &&& b) * 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro n
  have hAB : A &&& B < 2 ^ w := Nat.and_lt_two_pow _ hB
  rw [Nat.add_comm A, Nat.add_comm B, Nat.add_comm (A &&& B), Nat.mul_comm a, Nat.mul_comm b,
    Nat.mul_comm (a &&& b), Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hA,
    Nat.testBit_two_pow_mul_add _ hB, Nat.testBit_two_pow_mul_add _ hAB]
  split <;> simp [Nat.testBit_and]

end CFSG.KS.HNLocal.RowPf

namespace CFSG.OddStandard.SmallF3.HypA2Leaves

public theorem cl24_PSU_rel_odd {N E n' : ℕ} (hn' : 0 < n')
    (h : N * (2 * n') = n' * (n' - 1) / 2 * E) : 4 * N = (n' - 1) * E := by
  have ht := two_mul_choose n'
  have hc : (4 * N) * n' = ((n' - 1) * E) * n' := by nlinarith only [h, ht]
  exact Nat.eq_of_mul_eq_mul_right hn' hc

end CFSG.OddStandard.SmallF3.HypA2Leaves

namespace CFSG.KS.F2Orb24

public theorem brec_beq {α : Sort _} (a b : α) (x y : ℕ) :
    Bool.rec (motive := fun _ => α) a b (Nat.beq x y) = if x = y then b else a := by
  cases hb : Nat.beq x y
  · exact (ite_eq_right (Nat.ne_of_beq_eq_false hb)).symm
  · exact (ite_eq_left (Nat.eq_of_beq_eq_true hb)).symm

end CFSG.KS.F2Orb24

namespace CFSG.Quasithin.H13.Ch9.L34Q.KS

public theorem brec_imp (x b : Bool) :
    (Bool.rec (motive := fun _ => Bool) true x b) = (!b || x) := by
  cases b <;> rfl

end CFSG.Quasithin.H13.Ch9.L34Q.KS

namespace CFSG.SmithL6.CollK

public theorem testBit_land_sub_one : ∀ x : Nat, x ≠ 0 →
    ∃ i₀, x.testBit i₀ = true ∧ ∀ i, (x &&& (x - 1)).testBit i = (x.testBit i && i != i₀) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.even_or_odd x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have hy : y ≠ 0 := by omega
      obtain ⟨j, hj, hjb⟩ := ih y (by omega) hy
      refine ⟨j + 1, ?_, fun i => ?_⟩
      · rw [show y + y = 2 * y by omega, Nat.testBit_succ]
        simpa using hj
      · rw [show y + y = 2 * y by omega, land_pred_two_mul y hy]
        cases i with
        | zero => simp [Nat.testBit_zero, Nat.mul_mod_right]
        | succ i =>
          have h1 : 2 * y / 2 = y := by omega
          have h3 : 2 * (y &&& (y - 1)) / 2 = (y &&& (y - 1)) := by omega
          simp only [Nat.testBit_succ, h1, h3, hjb i]
          simp
    · refine ⟨0, by simp [Nat.testBit_zero], fun i => ?_⟩
      have e : (2 * y + 1) &&& (2 * y + 1 - 1) = 2 * y := by
        rw [show 2 * y + 1 - 1 = 2 * y by omega]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and]
        cases i with
        | zero => simp [Nat.testBit_zero, Nat.mul_mod_right]
        | succ i =>
          have h1 : (2 * y + 1) / 2 = y := by omega
          have h2 : 2 * y / 2 = y := by omega
          simp only [Nat.testBit_succ, h1, h2, Bool.and_self]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero, Nat.mul_mod_right]
      | succ i =>
        have h1 : (2 * y + 1) / 2 = y := by omega
        have h2 : 2 * y / 2 = y := by omega
        simp only [Nat.testBit_succ, h1, h2]
        simp

end CFSG.SmithL6.CollK
