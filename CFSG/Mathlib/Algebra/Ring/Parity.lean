module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Computability.Reduce
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Group
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Ring.Parity`

Lemmas about notions from `Mathlib.Algebra.Ring.Parity` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem add_one_dvd_pow_add_one (q : ℕ) {a : ℕ} (ha : Odd a) : q + 1 ∣ q ^ a + 1 := by
  simpa using Odd.nat_add_dvd_pow_add_pow q 1 ha

theorem card_mod_eight_of_not_dvd {q : ℕ} (hq : Odd q) (h : ¬ 16 ∣ q * (q ^ 2 - 1)) :
    q % 8 = 3 ∨ q % 8 = 5 := by
  obtain ⟨j, rfl⟩ := hq
  by_contra hcon
  push Not at hcon
  have h1 : (2 * j + 1) % 8 = 1 ∨ (2 * j + 1) % 8 = 7 := by omega
  apply h
  rcases h1 with h1 | h1
  · obtain ⟨k, hk⟩ : ∃ k, 2 * j + 1 = 8 * k + 1 := ⟨(2 * j + 1) / 8, by omega⟩
    rw [hk]
    have : (8 * k + 1) ^ 2 - 1 = 16 * (4 * k ^ 2 + k) := by
      have : (8 * k + 1) ^ 2 = 16 * (4 * k ^ 2 + k) + 1 := by ring
      omega
    rw [this]
    exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
  · obtain ⟨k, hk⟩ : ∃ k, 2 * j + 1 = 8 * k + 7 := ⟨(2 * j + 1) / 8, by omega⟩
    rw [hk]
    have : (8 * k + 7) ^ 2 - 1 = 16 * (4 * k ^ 2 + 7 * k + 3) := by
      have : (8 * k + 7) ^ 2 = 16 * (4 * k ^ 2 + 7 * k + 3) + 1 := by ring
      omega
    rw [this]
    exact Dvd.dvd.mul_left (dvd_mul_right _ _) _

theorem cbtPow_odd {M : Type*} [Monoid M] {w : M} (hw : w * w = 1) {n : ℕ} (hn : Odd n) :
    w ^ n = w := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_succ, pow_mul, sq, hw, one_pow, one_mul]

theorem coprime_three_two_pow_sub_one {n : ℕ} (hn : Odd n) : Nat.Coprime 3 (2 ^ n - 1) := by
  obtain ⟨m, rfl⟩ := hn
  have h4 : 4 ^ m % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h2 : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]
    norm_num [mul_comm]
  have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three, h2]
  omega

theorem coprime_two_pow_of_odd {m : ℕ} (k : ℕ) (hm : Odd m) : Nat.Coprime (2 ^ k) m :=
  (Nat.coprime_two_left.mpr hm).pow_left k

theorem eps_pow_of_odd {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {r : ℕ} (hr : Odd r) : ε ^ r = ε := by
  rcases hε with rfl | rfl
  · rw [one_pow]
  · exact hr.neg_one_pow

theorem eq_of_pow_mul_odd {a b r s : ℕ} (hr : Odd r) (hs : Odd s)
    (h : 2 ^ a * r = 2 ^ b * s) : a = b := by
  have h2 := congrArg (multiplicity 2 : ℕ → ℕ) h
  rw [Nat.multiplicity_mul (by positivity) hr.pos.ne',
    Nat.multiplicity_mul (by positivity) hs.pos.ne',
    Nat.multiplicity_prime_pow, Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hr)),
    multiplicity_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hs))] at h2
  omega

theorem eq_of_two_pow_mul {a b u v : ℕ} (hu : Odd u) (hv : Odd v) (h : 2 ^ a * u = 2 ^ b * v) :
    u = v := by
  rcases le_total a b with hab | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa using h'
    · exfalso
      have : 2 ∣ u := h' ▸ (dvd_pow_self 2 hd.ne').mul_right v
      exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr this)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa using h'
    · exfalso
      have : 2 ∣ v := h' ▸ (dvd_pow_self 2 hd.ne').mul_right u
      exact (Nat.not_even_iff_odd.mpr hv) (even_iff_two_dvd.mpr this)

theorem eq_one_of_pow_odd_sq {H : Type*} [Group H] {x : H} {n : ℕ} (hn : Odd n)
    (hx : x ^ n = 1) (hx2 : x ^ 2 = 1) : x = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rwa [pow_succ, pow_mul, hx2, one_pow, one_mul] at hx

theorem eq_one_of_pow_two_pow_of_pow_odd {G : Type*} [Group G] {z : G} {i n : ℕ}
    (h1 : z ^ (2 ^ i) = 1) (hn : Odd n) (h2 : z ^ n = 1) : z = 1 := by
  have hc : Nat.Coprime (2 ^ i) n := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hn)
  have := Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_pow_eq_one h1)
    (orderOf_dvd_of_pow_eq_one h2)
  exact orderOf_eq_one_iff.mp this

theorem eq_one_of_sq_of_odd {G : Type*} [Group G] {z : G} (hz : z * z = 1) {m : ℕ} (hm : Odd m)
    (hzm : z ^ m = 1) : z = 1 := by
  obtain ⟨t, rfl⟩ := hm
  have h2 : z ^ 2 = 1 := by rw [sq]; exact hz
  rw [pow_succ, pow_mul, h2, one_pow, one_mul] at hzm
  exact hzm

theorem eq_one_of_sq_of_odd_pow {H : Type} [Group H] {s : H} (hs : s * s = 1) {m : ℕ} (hm : Odd m)
    (h : s ^ m = 1) : s = 1 := by
  obtain ⟨k, rfl⟩ := hm
  have : s ^ (2 * k + 1) = s := by rw [pow_succ, pow_mul, pow_two, hs, one_pow, one_mul]
  rw [← this]; exact h

theorem eq_one_of_sq_of_pow_odd {G : Type*} [Group G] {t : G} {n : ℕ} (hn : Odd n)
    (h2 : t ^ 2 = 1) (htn : t ^ n = 1) : t = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rwa [pow_succ, pow_mul, h2, one_pow, one_mul] at htn

theorem eq_one_or_three_of_odd_dvd_six {n : ℕ} (hodd : Odd n) (hn : n ∣ 6) : n = 1 ∨ n = 3 := by
  have : n ∈ Nat.divisors 6 := by simp [hn]
  have h6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [h6] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd hodd (by decide)
  · exact Or.inr rfl
  · exact absurd hodd (by decide)

theorem even_mul_sq_sub_one {q : ℕ} (hq : Odd q) : Even (q * (q ^ 2 - 1)) := by
  have h1 : Even (q ^ 2 - 1) := Nat.Odd.sub_odd (hq.pow) odd_one
  exact h1.mul_left q

theorem even_mul_sq_sub_one_div_two {q : ℕ} (hq : Odd q) : Even (q * (q ^ 2 - 1) / 2) := by
  obtain ⟨k, rfl⟩ := hq
  have h1 : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]
    ring
  rw [h1, show (2 * k + 1) * (4 * (k * (k + 1))) = 2 * (2 * ((2 * k + 1) * (k * (k + 1)))) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]
  exact even_two_mul _

theorem exists_odd_of_pow_four_add_one {q : ℕ} (hq : Odd q) : ∃ m : ℕ, Odd m ∧ q ^ 4 + 1 = 2 * m := by
  obtain ⟨k, rfl⟩ := hq
  refine ⟨8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k + 1, ?_, by ring⟩
  exact ⟨4 * k ^ 4 + 8 * k ^ 3 + 6 * k ^ 2 + 2 * k, by ring⟩

theorem five_le_of_odd {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m) (hne : m ≠ 3) : 5 ≤ m := by
  obtain ⟨k, rfl⟩ := hm
  omega

theorem five_le_of_odd_of_three_lt {n : ℕ} (h : Odd n) (hn : 3 < n) : 5 ≤ n := by
  obtain ⟨m, hm⟩ := h
  omega

theorem five_not_dvd_two_pow_sub_one {n : ℕ} (hn : Odd n) : ¬ 5 ∣ 2 ^ n - 1 := by
  obtain ⟨a, rfl⟩ := hn
  have key : ∀ a : ℕ, 2 ^ (2 * a + 1) % 5 = 2 ∨ 2 ^ (2 * a + 1) % 5 = 3 := by
    intro a
    induction a with
    | zero => left; rfl
    | succ a ih =>
      have e : 2 ^ (2 * (a + 1) + 1) = 2 ^ (2 * a + 1) * 4 := by ring
      rw [e]
      generalize 2 ^ (2 * a + 1) = x at ih ⊢
      omega
  have h := key a
  generalize 2 ^ (2 * a + 1) = x at h ⊢
  omega

theorem four_dvd_sq_sub_one {q : ℕ} (hq : Odd q) : 4 ∣ q ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hq
  exact ⟨k * (k + 1), by
    have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    omega⟩

theorem gcd_sub_one_two_of_odd {q : ℕ} (hq : Odd q) : Nat.gcd (q - 1) 2 = 2 :=
  Nat.gcd_eq_right (by obtain ⟨k, rfl⟩ := hq; exact ⟨k, by omega⟩)

theorem gcd_three_two_pow_sub_one {n : ℕ} (hn : Odd n) : Nat.gcd 3 (2 ^ n - 1) = 1 := by
  obtain ⟨j, rfl⟩ := hn
  have h4 : 4 ^ j % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h2 : 2 ^ (2 * j + 1) = 2 * 4 ^ j := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ]
    ring
  have hnd : ¬ 3 ∣ 2 ^ (2 * j + 1) - 1 := by
    rw [h2]
    omega
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd

lemma gcd_two_sub_one_of_odd {a : ℕ} (ha : Odd a) : Nat.gcd 2 (a - 1) = 2 := by
  obtain ⟨u, hu⟩ := ha
  have : a - 1 = 2 * u := by omega
  rw [this]
  simp

theorem ksm_odd_dvd {z m k : ℕ} (hz : Odd z) (h : z ∣ m * 2 ^ k) : z ∣ m :=
  (Nat.Coprime.pow_right k (Nat.coprime_two_right.2 hz)).dvd_of_dvd_mul_right h

theorem l3u3_inn_two_pow_mod_three (f : ℕ) : (2 ^ f % 3 = 1 ∧ Even f) ∨ (2 ^ f % 3 = 2 ∧ Odd f) := by
  rcases Nat.even_or_odd' f with ⟨k, rfl | rfl⟩
  · left
    refine ⟨?_, ⟨k, by ring⟩⟩
    rw [pow_mul, Nat.pow_mod]
    norm_num
  · right
    refine ⟨?_, ⟨k, rfl⟩⟩
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num

theorem le_two_of_two_pow_dvd {j m : ℕ} (hm : Odd m) (h : 2 ^ j ∣ 2 * m) : 2 ^ j ≤ 2 := by
  have hc : Nat.Coprime (2 ^ j) m := Nat.Coprime.pow_left j (Nat.coprime_two_left.2 hm)
  have h2 : 2 ^ j ∣ 2 := hc.dvd_of_dvd_mul_right h
  exact Nat.le_of_dvd (by norm_num) h2

theorem mod_eight_of_two_part {p : ℕ} (hp : Odd p) (h : ¬ 2 ^ 4 ∣ p * (p ^ 2 - 1)) :
    p % 8 = 3 ∨ p % 8 = 5 := by
  have h16 : p % 8 = 1 ∨ p % 8 = 7 → 16 ∣ p ^ 2 - 1 := by
    intro hp8
    have hsq : p ^ 2 % 16 = 1 := by
      have h' : p % 16 = 1 ∨ p % 16 = 7 ∨ p % 16 = 9 ∨ p % 16 = 15 := by omega
      rw [Nat.pow_mod]
      rcases h' with h' | h' | h' | h' <;> rw [h']
    generalize p ^ 2 = X at hsq ⊢
    omega
  obtain ⟨t, ht⟩ := hp
  by_contra hcon
  have h17 : p % 8 = 1 ∨ p % 8 = 7 := by omega
  exact h (Dvd.dvd.mul_left (by norm_num; exact h16 h17) p)

theorem nb_sq_dvd_of_dvd_two_pow_mul {q a M : ℕ} (hq : Odd q) (h : q ^ 2 ∣ 2 ^ a * M) :
    q ^ 2 ∣ M :=
  (Nat.Coprime.pow 2 a (Nat.coprime_two_right.mpr hq)).dvd_of_dvd_mul_left h

theorem not_three_dvd_two_pow_sub_one {n : ℕ} (hn : Odd n) : ¬ 3 ∣ 2 ^ n - 1 := by
  obtain ⟨m, rfl⟩ := hn
  have h4 : 4 ^ m % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have h : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [h]
  omega

theorem nsmul_odd_eq {M : Type*} [AddCommGroup M] (hM : ∀ x : M, x + x = 0) {k : ℕ}
    (hk : Odd k) (x : M) : k • x = x := by
  obtain ⟨j, rfl⟩ := hk
  rw [add_nsmul, mul_nsmul, one_nsmul, two_nsmul, hM x, nsmul_zero, zero_add]

theorem odd_card_N {m : ℕ} (h : m = 1 ∨ m = 3) : Odd m := by
  rcases h with rfl | rfl <;> decide

theorem odd_cofactor (b : ℕ) :
    Odd ((2 ^ (2 * b + 1) - 1) ^ 2 * (2 ^ (2 * b + 1) + 1) ^ 2 *
      ((2 ^ (2 * b + 1)) ^ 2 + 1) ^ 2 * ((2 ^ (2 * b + 1)) ^ 2 - 2 ^ (2 * b + 1) + 1) *
      ((2 ^ (2 * b + 1)) ^ 4 - (2 ^ (2 * b + 1)) ^ 2 + 1)) := by
  have hQe : Even (2 ^ (2 * b + 1)) := (Nat.even_pow.2 ⟨even_two, by omega⟩)
  have hQ2 : 2 ≤ 2 ^ (2 * b + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 2 ^ (2 * b + 1) = Q at hQe hQ2 ⊢
  have hQ2e : Even (Q ^ 2) := Nat.even_pow.2 ⟨hQe, by norm_num⟩
  have hQ4e : Even (Q ^ 4) := Nat.even_pow.2 ⟨hQe, by norm_num⟩
  have h1 : Q ≤ Q ^ 2 := by nlinarith
  have h2 : Q ^ 2 ≤ Q ^ 4 := by nlinarith
  refine Odd.mul (Odd.mul (Odd.mul (Odd.mul ?_ ?_) ?_) ?_) ?_
  · exact Odd.pow (Nat.Even.sub_odd (by omega) hQe odd_one)
  · exact Odd.pow hQe.add_one
  · exact Odd.pow hQ2e.add_one
  · exact ((Nat.even_sub h1).2 (iff_of_true hQ2e hQe)).add_one
  · exact ((Nat.even_sub h2).2 (iff_of_true hQ4e hQ2e)).add_one

theorem odd_cofactor_psu3 {f : ℕ} (hf : 1 ≤ f) :
    Odd (((2 ^ f) ^ 2 - 1) * ((2 ^ f) ^ 3 + 1)) := by
  have hq'ev : Even (2 ^ f) := (Nat.even_pow.2 ⟨even_two, by omega⟩)
  refine Odd.mul ?_ ?_
  · have h4 : 1 ≤ (2 ^ f) ^ 2 := Nat.one_le_pow _ _ (by positivity)
    have hev : Even ((2 ^ f) ^ 2) := (Nat.even_pow.2 ⟨hq'ev, by norm_num⟩)
    rcases hev with ⟨r, hr⟩
    exact ⟨r - 1, by omega⟩
  · have hev : Even ((2 ^ f) ^ 3) := (Nat.even_pow.2 ⟨hq'ev, by norm_num⟩)
    rcases hev with ⟨r, hr⟩
    exact ⟨r, by omega⟩

theorem odd_dvd_of_dvd_two_pow_mul {d n : ℕ} (k : ℕ) (hd : Odd d) (h : d ∣ 2 ^ k * n) :
    d ∣ n :=
  (Nat.Coprime.pow_right k hd.coprime_two_right).dvd_of_dvd_mul_left h

theorem odd_dvd_twelve {z : ℕ} (h : z ∣ 12) (ho : Odd z) : z = 1 ∨ z = 3 := by
  have hz : z ≤ 12 := Nat.le_of_dvd (by norm_num) h
  interval_cases z <;> simp_all [Nat.odd_iff]

theorem odd_dvd_two {n : ℕ} (hodd : Odd n) (h : n ∣ 2) : n = 1 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
  · exact h1
  · rw [h2] at hodd; obtain ⟨k, hk⟩ := hodd; omega

theorem odd_four_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : Odd (4 ^ n - 1) :=
  Nat.Even.sub_odd (Nat.one_le_pow _ _ (by norm_num))
    (Nat.even_pow.mpr ⟨by decide, by omega⟩) odd_one

theorem odd_gcd_three (m : ℕ) : Odd (Nat.gcd 3 m) :=
  Odd.of_dvd_nat (by decide) (Nat.gcd_dvd_left 3 m)

theorem odd_mul_two_pow_eq {x y i j : ℕ} (hx : Odd x) (hy : Odd y)
    (h : x * 2 ^ i = y * 2 ^ j) : x = y := by
  have hcx : Nat.Coprime x (2 ^ j) :=
    Nat.Coprime.pow_right j ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd
      Nat.prime_two).mpr (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hx)))))
  have hcy : Nat.Coprime y (2 ^ i) :=
    Nat.Coprime.pow_right i ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd
      Nat.prime_two).mpr (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hy)))))
  have h1 : x ∣ y * 2 ^ j := ⟨2 ^ i, h.symm⟩
  have h2 : y ∣ x * 2 ^ i := ⟨2 ^ j, h⟩
  exact Nat.dvd_antisymm (hcx.dvd_of_dvd_mul_right h1) (hcy.dvd_of_dvd_mul_right h2)

theorem odd_of_pow_mod_eight {p f : ℕ} (hp : Odd p) (h8 : p ^ f % 8 = 3 ∨ p ^ f % 8 = 5) :
    Odd f := by
  rcases Nat.even_or_odd f with ⟨g, hg⟩ | hodd
  · exfalso
    have h1 : p ^ f = (p ^ g) ^ 2 := by rw [hg, ← two_mul, pow_mul']
    obtain ⟨c, hc⟩ := hp.pow (n := g)
    obtain ⟨d, hd⟩ := Nat.even_mul_succ_self c
    have h2 : (p ^ g) ^ 2 = 8 * d + 1 := by
      calc (p ^ g) ^ 2 = 4 * (c * (c + 1)) + 1 := by rw [hc]; ring
        _ = 8 * d + 1 := by rw [hd]; ring
    omega
  · exact hodd

theorem odd_of_pow_mod_eight_ne_one {p f : ℕ} (hp : Odd p) (h8 : p ^ f % 8 ≠ 1) : Odd f := by
  by_contra h
  obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp h
  apply h8
  have hodd : Odd (p ^ k) := hp.pow
  have h1 : 8 ∣ (p ^ k) ^ 2 - 1 := Nat.eight_dvd_sq_sub_one_of_odd hodd
  have h2 : 1 ≤ (p ^ k) ^ 2 := Nat.one_le_pow _ _ hodd.pos
  rw [show p ^ (k + k) = (p ^ k) ^ 2 by rw [sq, ← pow_add]]
  omega

theorem odd_of_pow_mod_four_eq_three {p f : ℕ} (h : p ^ f % 4 = 3) : Odd f := by
  rcases Nat.even_or_odd f with ⟨k, rfl⟩ | hf
  · exfalso
    rw [pow_add, Nat.mul_mod] at h
    have hr : p ^ k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases hr' : p ^ k % 4 <;> omega
  · exact hf

theorem odd_of_three_dvd_two_pow_add_one {n : ℕ} (h : 3 ∣ 2 ^ n + 1) : Odd n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ho
  · have : 2 ^ (k + k) % 3 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    omega
  · exact ho

theorem odd_pow_add_one_of_even {q n : ℕ} (hq : Even q) (hn : 1 ≤ n) : Odd (q ^ n + 1) :=
  ((Nat.even_pow' (by omega)).mpr hq).add_one

theorem odd_pow_four_sub_sq_add_one (q : ℕ) : Odd (q ^ 4 - q ^ 2 + 1) := by
  have h : q ^ 4 - q ^ 2 = q ^ 2 * (q ^ 2 - 1) := by
    rw [Nat.mul_sub_one, ← pow_add]
  rw [h]
  exact (Nat.even_mul_pred_self (q ^ 2)).add_one

theorem odd_pow_pow_sub_one {a : ℕ} (ha : 1 ≤ a) {j : ℕ} (hj : 1 ≤ j) : Odd ((2 ^ a) ^ j - 1) := by
  have h : Even ((2 ^ a) ^ j) := (Nat.even_pow' (by omega)).mpr ((Nat.even_pow' (by omega)).mpr
    even_two)
  have h1 : 1 ≤ (2 ^ a) ^ j := Nat.one_le_pow _ _ (by positivity)
  obtain ⟨m, hm⟩ := h
  exact ⟨m - 1, by omega⟩

theorem odd_pred_of_even {x : ℕ} (hx : Even x) (h0 : 0 < x) : Odd (x - 1) := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨c - 1, by omega⟩

theorem odd_sq_mod_eight {m : ℕ} (hm : Odd m) : (m * m) % 8 = 1 := by
  have h : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
    obtain ⟨k, hk⟩ := hm
    omega
  rw [Nat.mul_mod]
  rcases h with h | h | h | h <;> rw [h]

theorem odd_sq_sub_one {n : ℕ} (hn : n ≠ 0) : Odd ((2 ^ n) ^ 2 - 1) := by
  have : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  rw [Nat.odd_sub this]
  simp [Nat.even_pow, hn]

theorem odd_two_pow_add_one_of_pos {n : ℕ} (hn : 1 ≤ n) : Odd (2 ^ n + 1) :=
  (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one

theorem odd_two_pow_sq_add_one {n : ℕ} (hn : 1 ≤ n) : Odd ((2 ^ n) ^ 2 + 1) := by
  have hq : Even (2 ^ n) := (Nat.even_pow).mpr ⟨by norm_num, by omega⟩
  exact ((Nat.even_pow).mpr ⟨hq, by norm_num⟩).add_one

theorem odd_two_pow_sub_one' {e : ℕ} (he : 1 ≤ e) : Odd (2 ^ e - 1) :=
  Nat.Even.sub_odd Nat.one_le_two_pow ((Nat.even_pow' (by omega)).mpr even_two) odd_one

theorem osg_odd_two_pow_sub_one {f : ℕ} (hf : f ≠ 0) : Odd (2 ^ f - 1) := by
  have h2 : 2 ∣ 2 ^ f := dvd_pow_self 2 hf
  have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
  rw [Nat.odd_iff]
  omega

theorem pow_odd_eq_self_of_sq_eq_one {G : Type*} [Monoid G] {x : G} (h2 : x ^ 2 = 1) {m : ℕ}
    (hm : Odd m) : x ^ m = x := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_succ, pow_mul, h2, one_pow, one_mul]

theorem pow_odd_inverts {G : Type*} [Group G] {g x : G} (h : g * x * g⁻¹ = x⁻¹) {m : ℕ}
    (hm : Odd m) : g ^ m * x * (g ^ m)⁻¹ = x⁻¹ := by
  obtain ⟨k, rfl⟩ := hm
  have h2 : g * x⁻¹ * g⁻¹ = x := by
    calc g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      _ = x := by rw [h, inv_inv]
  induction k with
  | zero => simpa using h
  | succ k ih =>
    calc g ^ (2 * (k + 1) + 1) * x * (g ^ (2 * (k + 1) + 1))⁻¹
        = g * (g * (g ^ (2 * k + 1) * x * (g ^ (2 * k + 1))⁻¹) * g⁻¹) * g⁻¹ := by group
      _ = x⁻¹ := by rw [ih, h2, h]

theorem pow_odd_of_sq_eq_one {G : Type*} [Group G] {ε : G} (h : ε ^ 2 = 1) {r : ℕ} (hr : Odd r) :
    ε ^ r = ε := by
  obtain ⟨u, rfl⟩ := hr
  rw [pow_succ, pow_mul, h, one_pow, one_mul]

theorem psl2_card_two_part {n : ℕ} (h8 : n % 8 = 3 ∨ n % 8 = 5) :
    ∃ k, Odd k ∧ n * (n ^ 2 - 1) / 2 = 4 * k := by
  rcases h8 with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, n = 8 * j + 3 := ⟨n / 8, by omega⟩
    refine ⟨(8 * j + 3) * (8 * j ^ 2 + 6 * j + 1), ?_, ?_⟩
    · exact Odd.mul ⟨4 * j + 1, by ring⟩ ⟨4 * j ^ 2 + 3 * j, by ring⟩
    · have h1 : (8 * j + 3) ^ 2 - 1 = 8 * (8 * j ^ 2 + 6 * j + 1) := by
        have : (8 * j + 3) ^ 2 = 8 * (8 * j ^ 2 + 6 * j + 1) + 1 := by ring
        omega
      rw [h1]
      have h2 : (8 * j + 3) * (8 * (8 * j ^ 2 + 6 * j + 1)) =
          2 * (4 * ((8 * j + 3) * (8 * j ^ 2 + 6 * j + 1))) := by ring
      rw [h2, Nat.mul_div_cancel_left _ (by norm_num)]
  · obtain ⟨j, rfl⟩ : ∃ j, n = 8 * j + 5 := ⟨n / 8, by omega⟩
    refine ⟨(8 * j + 5) * (8 * j ^ 2 + 10 * j + 3), ?_, ?_⟩
    · exact Odd.mul ⟨4 * j + 2, by ring⟩ ⟨4 * j ^ 2 + 5 * j + 1, by ring⟩
    · have h1 : (8 * j + 5) ^ 2 - 1 = 8 * (8 * j ^ 2 + 10 * j + 3) := by
        have : (8 * j + 5) ^ 2 = 8 * (8 * j ^ 2 + 10 * j + 3) + 1 := by ring
        omega
      rw [h1]
      have h2 : (8 * j + 5) * (8 * (8 * j ^ 2 + 10 * j + 3)) =
          2 * (4 * ((8 * j + 5) * (8 * j ^ 2 + 10 * j + 3))) := by ring
      rw [h2, Nat.mul_div_cancel_left _ (by norm_num)]

theorem sixteen_dvd {r : ℕ} (hr : Odd r) : 16 ∣ r ^ 2 * ((r ^ 2) ^ 2 - 1) := by
  have h2 : r % 2 = 1 := Nat.odd_iff.1 hr
  have h16 : ∀ k : ℕ, k < 16 → k % 2 = 1 → k ^ 4 % 16 = 1 := by decide
  have hmod : (r ^ 2) ^ 2 % 16 = 1 := by
    have e : (r ^ 2) ^ 2 = r ^ 4 := by ring
    rw [e, Nat.pow_mod]
    exact h16 (r % 16) (Nat.mod_lt _ (by norm_num)) (by omega)
  have hpos : 1 ≤ (r ^ 2) ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hr.pos)
  have : 16 ∣ (r ^ 2) ^ 2 - 1 := (Nat.modEq_iff_dvd' hpos).1 (by
    unfold Nat.ModEq
    rw [hmod])
  exact Dvd.dvd.mul_left this _

theorem sixteen_dvd_fourth_sub {q : ℕ} (hq : Odd q) : 16 ∣ q ^ 4 - 1 := by
  have hq' : q % 2 = 1 := Nat.odd_iff.1 hq
  have hpos : 0 < q := hq.pos
  have h16 : q ^ 4 % 16 = 1 := by
    have key : ∀ r : Fin 16, r.val % 2 = 1 → r.val ^ 4 % 16 = 1 := by decide
    have := key ⟨q % 16, Nat.mod_lt _ (by norm_num)⟩ (by simp only; omega)
    rw [Nat.pow_mod]
    exact this
  have h1 : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ hpos
  omega

theorem sixteen_dvd_of_odd {q : ℕ} (hq : Odd q) :
    16 ∣ (q ^ 2 - 1) * (q ^ 3 - 1) ∧ 16 ∣ (q ^ 2 - 1) * (q ^ 3 + 1) := by
  obtain ⟨k, rfl⟩ := hq
  have h1 : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := Nat.sub_eq_of_eq_add (by ring)
  have h2 : (2 * k + 1) ^ 3 - 1 = 2 * (k * (4 * k ^ 2 + 6 * k + 3)) :=
    Nat.sub_eq_of_eq_add (by ring)
  have h3 : (2 * k + 1) ^ 3 + 1 = 2 * ((k + 1) * (4 * k ^ 2 + 2 * k + 1)) := by ring
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
  rw [h1, h2, h3, hj]
  exact ⟨⟨j * (k * (4 * k ^ 2 + 6 * k + 3)), by ring⟩,
    ⟨j * ((k + 1) * (4 * k ^ 2 + 2 * k + 1)), by ring⟩⟩

lemma sq_mod_eight_of_odd {x : ℕ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  have h2 : x % 2 = 1 := Nat.odd_iff.mp hx
  have hx8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases hx8 with h | h | h | h <;> rw [h]

theorem sq_two_pow_mod_five {f : ℕ} (hf : Odd f) : (2 ^ f) ^ 2 % 5 = 4 := by
  obtain ⟨k, rfl⟩ := hf
  rw [← pow_mul, show (2 * k + 1) * 2 = 4 * k + 2 by ring, pow_add, pow_mul]
  norm_num [Nat.mul_mod, Nat.pow_mod]

theorem three_dvd_two_pow_add_one {e : ℕ} (he : Odd e) : 3 ∣ 2 ^ e + 1 := by
  simpa using Odd.nat_add_dvd_pow_add_pow 2 1 he

theorem three_pow_mod_eight_of_odd {f : ℕ} (hf : Odd f) : 3 ^ f % 8 = 3 := by
  obtain ⟨a, rfl⟩ := hf
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem three_pow_odd (a : ℕ) : Odd (3 ^ a) := Odd.pow (by decide)

theorem toNat_odd {q i : ℕ} (hi : Odd i) :
    (((q : ℤ) ^ i - (-1 : ℤ) ^ i).toNat) = q ^ i + 1 := by
  rw [hi.neg_one_pow]
  have h : ((q : ℤ) ^ i) = ((q ^ i : ℕ) : ℤ) := by push_cast; rfl
  rw [h]
  omega

theorem two_dvd_pow_add_one {q : ℕ} (hq : Odd q) (n : ℕ) : 2 ∣ q ^ n + 1 := by
  obtain ⟨k, hk⟩ : Odd (q ^ n) := hq.pow
  omega

theorem two_dvd_pow_sub_one {q : ℕ} (hq : Odd q) (n : ℕ) : 2 ∣ q ^ n - 1 := by
  obtain ⟨k, hk⟩ : Odd (q ^ n) := hq.pow
  omega

theorem two_dvd_sq_sub_one {p : ℕ} (hp : Odd p) : 2 ∣ p ^ 2 - 1 :=
  (Nat.Odd.sub_odd (hp.pow) odd_one).two_dvd

theorem two_dvd_sub_one_of_odd {p : ℕ} (hp : Odd p) : 2 ∣ p - 1 := by
  rcases hp with ⟨k, hk⟩
  omega

theorem two_pow_dvd_of_odd_mul {k a b : ℕ} (hb : Odd b) (h : 2 ^ k ∣ a * b) : 2 ^ k ∣ a :=
  (Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hb)).dvd_of_dvd_mul_right h

theorem two_pow_eq_of_mul_odd {a b o₁ o₂ : ℕ} (h : 2 ^ a * o₁ = 2 ^ b * o₂) (h₁ : Odd o₁)
    (h₂ : Odd o₂) : a = b := by
  have key : ∀ {a b o₁ o₂ : ℕ}, 2 ^ a * o₁ = 2 ^ b * o₂ → Odd o₁ → a < b → False := by
    intro a b o₁ o₂ h h₁ hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [show a + c + 1 = a + (c + 1) by ring, pow_add, mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rw [h', pow_succ, mul_assoc] at h₁
    exact Nat.not_odd_iff_even.mpr ((even_two_mul _).mul_left _) h₁
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (key h h₁ hab).elim
  · exact hab
  · exact (key h.symm h₂ hab).elim

theorem two_pow_mod_three_odd {f : ℕ} (hf : Odd f) : 2 ^ f % 3 = 2 := by
  obtain ⟨k, rfl⟩ := hf
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem two_pow_mul_odd_eq {a b r s : ℕ} (hr : Odd r) (hs : Odd s)
    (h : 2 ^ a * r = 2 ^ b * s) : a = b ∧ r = s := by
  have h2 := congrArg (padicValNat 2) h
  have hr2 : ¬ 2 ∣ r := by have := Nat.odd_iff.mp hr; omega
  have hs2 : ¬ 2 ∣ s := by have := Nat.odd_iff.mp hs; omega
  simp only [Nat.padicValNat_def] at h2
  rw [Nat.multiplicity_mul (by positivity) hr.pos.ne',
    Nat.multiplicity_mul (by positivity) hs.pos.ne',
    Nat.multiplicity_prime_pow, Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hr2,
    multiplicity_eq_zero_of_not_dvd hs2, add_zero, add_zero] at h2
  subst h2
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

theorem two_pow_odd_mod_five {n : ℕ} (hn : Odd n) : 2 ^ n % 5 = 2 ∨ 2 ^ n % 5 = 3 := by
  obtain ⟨m, rfl⟩ := hn
  induction m with
  | zero => left; norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, pow_add, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

theorem uc22pw_two_pow_mul_unique {e m e' m' : ℕ} (hm : Odd m) (hm' : Odd m')
    (h : 2 ^ e * m = 2 ^ e' * m') : e = e' ∧ m = m' := by
  have hv : ∀ {a b : ℕ}, Odd b → padicValNat 2 (2 ^ a * b) = a := by
    intro a b hb

    have hb0 : b ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hb)
    rw [Nat.padicValNat_def, multiplicity_base_pow_mul (by norm_num) hb0 a,
      multiplicity_eq_zero_of_not_dvd (by simpa [even_iff_two_dvd] using Nat.not_even_iff_odd.2 hb)]
    simp
  have he : e = e' := by
    have := congrArg (padicValNat 2) h
    rwa [hv hm, hv hm'] at this
  subst he
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem conj_eq_of_commute_commutator {y q : G} {r : ℕ} (hr : Odd r) (hy : y ^ r = 1)
    (hc2 : ∃ b : ℕ, (y * q * y⁻¹ * q⁻¹) ^ (2 ^ b) = 1)
    (hcomm : y * (y * q * y⁻¹ * q⁻¹) = (y * q * y⁻¹ * q⁻¹) * y) : y * q * y⁻¹ = q := by
  set c := y * q * y⁻¹ * q⁻¹ with hc
  have hyc : y * c * y⁻¹ = c := by rw [hcomm]; group
  have hyck : ∀ k : ℕ, y * c ^ k * y⁻¹ = c ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc y * c ^ (k + 1) * y⁻¹ = (y * c ^ k * y⁻¹) * (y * c * y⁻¹) := by rw [pow_succ]; group
        _ = c ^ (k + 1) := by rw [ih, hyc, pow_succ]
  have hpow : ∀ k : ℕ, y ^ k * q * (y ^ k)⁻¹ = c ^ k * q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc y ^ (k + 1) * q * (y ^ (k + 1))⁻¹ = y * (y ^ k * q * (y ^ k)⁻¹) * y⁻¹ := by
            rw [pow_succ']; group
        _ = (y * c ^ k * y⁻¹) * (y * q * y⁻¹) := by rw [ih]; group
        _ = c ^ k * (c * q) := by rw [hyck k, hc]; group
        _ = c ^ (k + 1) * q := by rw [pow_succ]; group
  have hcr : c ^ r = 1 := by
    have h1 := hpow r
    rw [hy] at h1
    have : q = c ^ r * q := by simpa using h1
    have h2 := congrArg (fun z => z * q⁻¹) this
    simpa using h2.symm
  obtain ⟨b, hb⟩ := hc2
  have hdvd1 : orderOf c ∣ r := orderOf_dvd_of_pow_eq_one hcr
  have hdvd2 : orderOf c ∣ 2 ^ b := orderOf_dvd_of_pow_eq_one hb
  have hcop : Nat.Coprime r (2 ^ b) := Nat.Coprime.pow_right b ((Nat.coprime_two_right).2 hr)
  have h1 : orderOf c = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd1 hdvd2
  have hc1 : c = 1 := orderOf_eq_one_iff.1 h1
  have : y * q * y⁻¹ * q⁻¹ * q = q := by rw [← hc, hc1, one_mul]
  simpa using this

omit [Finite G] in
theorem eq_one_of_odd_pow_of_two_pow {a : G} {r k : ℕ} (hr : Odd r) (ha : a ^ r = 1)
    (hk : a ^ (2 ^ k) = 1) : a = 1 := by
  have h1 := orderOf_dvd_of_pow_eq_one ha
  have h2 := orderOf_dvd_of_pow_eq_one hk
  have hcop : Nat.Coprime r (2 ^ k) := Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hr)
  have h3 : orderOf a = 1 := Nat.eq_one_of_dvd_coprimes hcop h1 h2
  exact orderOf_eq_one_iff.mp h3

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem pow_odd_of_mul_self {h : X} (hh : h * h = 1) {m : ℕ} (hm : Odd m) : h ^ m = h := by
  obtain ⟨j, rfl⟩ := hm
  rw [pow_succ, pow_mul, pow_two, hh, one_pow, one_mul]

end

section

open scoped Pointwise
variable {A : Type*} [Group A]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem eq_one_of_two_pow {c : G} {k m : ℕ} (hk : c ^ (2 ^ k) = 1) (hm : c ^ m = 1)
    (hodd : Odd m) : c = 1 := by
  have hcop : Nat.Coprime (2 ^ k) m := by
    refine Nat.Coprime.pow_left k ?_
    refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_
    intro h2
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)
  have := pow_gcd_eq_one.2 ⟨hk, hm⟩
  rwa [hcop, pow_one] at this

end

section

theorem binary_parameter_predecessor_odd (n : ℕ) (hn : n ≠ 0) : Odd (2 ^ n - 1) :=
  Nat.Even.sub_odd Nat.one_le_two_pow ((Nat.even_pow' hn).2 even_two) odd_one

theorem dsa6_odd_dvd24 {k : ℕ} (hk : k ∣ 24) (ho : Odd k) : k = 1 ∨ k = 3 := by
  have hle : k ≤ 24 := Nat.le_of_dvd (by norm_num) hk
  interval_cases k
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | (exfalso; revert hk ho; decide)

theorem dvd_of_odd_of_dvd_four_mul {n m : ℕ} (hn : Odd n) (h : n ∣ 4 * m) : n ∣ m := by
  have hcop : Nat.Coprime n (2 ^ 2) := Nat.Coprime.pow_right 2 (Nat.coprime_two_left.mpr hn).symm
  exact hcop.dvd_of_dvd_mul_left (by simpa using h)

theorem dvd_three_of_dvd_six {n : ℕ} (h6 : n ∣ 6) (hn : Odd n) : n ∣ 3 := by
  have hle : n ≤ 6 := Nat.le_of_dvd (by norm_num) h6
  interval_cases n <;> simp_all <;> contradiction

theorem eight_dvd_pow_two_mul_sub_one {Q : ℕ} (hQ : Odd Q) (k : ℕ) : 8 ∣ Q ^ (2 * k) - 1 := by
  exact (Nat.eight_dvd_sq_sub_one_of_odd hQ).trans (Nat.pow_sub_one_dvd_pow_sub_one Q (dvd_mul_right 2 k))

theorem eq_one_of_mul_self_of_pow_odd {M : Type*} [Monoid M] {a : M} (h2 : a * a = 1) {r : ℕ}
    (hr : Odd r) (har : a ^ r = 1) : a = 1 := by
  obtain ⟨j, rfl⟩ := hr
  rw [pow_succ, pow_mul, sq, h2, one_pow, one_mul] at har
  exact har

theorem eq_one_of_odd_of_dvd_four {m : ℕ} (hm : Odd m) (h : m ∣ 4) : m = 1 :=
  Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 hm)) h

theorem eq_one_of_pow_two_of_odd614 {Y : Type*} [Group Y] {x : Y} {j c : ℕ}
    (h2 : x ^ 2 ^ j = 1) (hc : x ^ c = 1) (hodd : Odd c) : x = 1 := by
  have hcop : Nat.Coprime (2 ^ j) c := Nat.Coprime.pow_left j hodd.coprime_two_right.symm
  have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hc)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at h
  exact orderOf_eq_one_iff.mp h

theorem eq_zero_of_odd_two_pow {m : ℕ} (h : Odd (2 ^ m)) : m = 0 := by
  by_contra hm
  exact (Nat.not_even_iff_odd.mpr h) (by rw [Nat.even_pow]; exact ⟨even_two, hm⟩)

theorem gcd_two_pow_eq_one {a x : ℕ} (hx : Odd x) : Nat.gcd (2 ^ a) x = 1 :=
  Nat.Coprime.pow_left a (Nat.coprime_two_left.2 hx)

lemma ggoOddTwoPowAddOne {f : ℕ} (hf : 0 < f) : Odd (2 ^ f + 1) :=
  Even.add_odd (even_iff_two_dvd.mpr (dvd_pow_self 2 hf.ne')) odd_one

lemma k328dpl2_odd_two_pow_sub_one (k : ℕ) (hk : 1 ≤ k) : Odd (2 ^ k - 1) := by
  have h2 : Even (2 ^ k) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  exact Nat.Even.sub_odd (Nat.one_le_pow k 2 (by norm_num)) h2 odd_one

theorem ksm_gcd_two_odd {m : ℕ} (hm : Odd m) : Nat.gcd 2 m = 1 :=
  Nat.coprime_two_left.2 hm

theorem not_five_dvd_two_pow_add_one {n : ℕ} (hn : Odd n) : ¬ 5 ∣ 2 ^ n + 1 := by
  intro h
  have h' : ((2 ^ n + 1 : ℕ) : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h'
  obtain ⟨k, rfl⟩ := hn
  rw [pow_succ, pow_mul, show (2 : ZMod 5) ^ 2 = -1 by decide] at h'
  rcases neg_one_pow_eq_or (ZMod 5) k with h1 | h1 <;> rw [h1] at h' <;> revert h' <;> decide

theorem numerator_even_of_odd {q : ℕ} (hq : Odd q) : 2 ∣ q * (q ^ 2 - 1) := by
  exact dvd_mul_of_dvd_right ((hq.pow.tsub_odd odd_one).two_dvd) q

lemma odd_bezout (n : ℕ) (hn : Odd n) : ∃ a b : ℤ, a * (n : ℤ) + b * 2 = 1 := by
  have hcop : Nat.Coprime 2 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact (by
      have h : ¬ Even n := Nat.not_even_iff_odd.mpr hn
      simpa [even_iff_two_dvd] using h)
  rcases (Nat.Coprime.isCoprime hcop) with ⟨a, b, h⟩
  refine ⟨b, a, ?_⟩
  simpa [add_comm, mul_comm] using h

/-- If an odd divisor `d` divides `n - 1` and `n` is an odd nontrivial
integer, then `n` is at least `2d + 1`. -/
theorem odd_divisor_sub_one_lower_bound
    {d n : ℕ}
    (hdodd : Odd d)
    (hnodd : Odd n)
    (hngt : 1 < n)
    (hdvd : d ∣ n - 1) :
    2 * d + 1 ≤ n := by
  rcases hdvd with ⟨c, hc⟩
  have hn_eq : n = d * c + 1 := by
    have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    omega
  have hc_ne_zero : c ≠ 0 := by
    intro hc0
    have : n = 1 := by simpa [hc0] using hn_eq
    omega
  have hc_ne_one : c ≠ 1 := by
    intro hc1
    have hn_even : Even n := by
      rw [hn_eq, hc1]
      simpa [mul_one] using hdodd.add_one
    exact (Nat.not_odd_iff_even.mpr hn_even) hnodd
  have hcge : 2 ≤ c := by omega
  have hmul : d * 2 ≤ d * c := Nat.mul_le_mul_left d hcge
  omega

theorem odd_dvd_of_dvd_two_mul {e i : ℕ} (he : Odd e) (h : e ∣ 2 * i) : e ∣ i :=
  (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp (Nat.coprime_two_left.mpr he))) h

theorem odd_mul_c {c u : ℕ} (hc : c = 1 ∨ c = 3) (hu : Odd u) : Odd (c * u) := by
  rcases hc with rfl | rfl
  · simpa using hu
  · exact Odd.mul (by decide) hu

theorem odd_pow_mod_five (l : ℕ) (hl : Odd l) :
    2 ^ l % 5 = 2 ∨ 2 ^ l % 5 = 3 := by
  rcases hl with ⟨k, hk⟩
  rcases Nat.even_or_odd' k with ⟨r, hr | hr⟩
  · left
    rw [hk, hr]
    have hexp : 2 * (2 * r) + 1 = 4 * r + 1 := by omega
    rw [hexp, pow_add, pow_mul, Nat.mul_mod]
    have h16 : 16 ^ r % 5 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    norm_num [h16]
  · right
    rw [hk, hr]
    have hexp : 2 * (2 * r + 1) + 1 = 4 * r + 3 := by omega
    rw [hexp, pow_add, pow_mul, Nat.mul_mod]
    have h16 : 16 ^ r % 5 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    norm_num [h16]

theorem odd_pow_sq_sub_one (m : ℕ) (hm : 1 ≤ m) : Odd ((2 ^ m) ^ 2 - 1) := by
  have h1 : 1 ≤ (2 ^ m) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  have h2 : Even ((2 ^ m) ^ 2) :=
    Nat.even_pow.mpr ⟨Nat.even_pow.mpr ⟨even_two, by omega⟩, by norm_num⟩
  obtain ⟨c, hc⟩ := h2
  exact ⟨c - 1, by omega⟩

theorem odd_sl3_part {e : ℕ} (he : 1 ≤ e) :
    Odd (((2 ^ e) ^ 2 - 1) * ((2 ^ e) ^ 3 - 1)) ∧
      Odd (((2 ^ e) ^ 2 - 1) * ((2 ^ e) ^ 3 + 1)) := by
  have hE : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have hE2 : 2 ∣ (2 ^ e) ^ 2 := dvd_pow hE (by norm_num)
  have hE3 : 2 ∣ (2 ^ e) ^ 3 := dvd_pow hE (by norm_num)
  have hpos2 : 0 < (2 ^ e) ^ 2 := by positivity
  have hpos3 : 0 < (2 ^ e) ^ 3 := by positivity
  have o2 : Odd ((2 ^ e) ^ 2 - 1) := Nat.odd_iff.mpr (by omega)
  have o3 : Odd ((2 ^ e) ^ 3 - 1) := Nat.odd_iff.mpr (by omega)
  have o3' : Odd ((2 ^ e) ^ 3 + 1) := Nat.odd_iff.mpr (by omega)
  exact ⟨Nat.odd_mul.mpr ⟨o2, o3⟩, Nat.odd_mul.mpr ⟨o2, o3'⟩⟩

theorem odd_sub_one_of_even {q : ℕ} (hq : Even q) (h2 : 2 ≤ q) : Odd (q - 1) := by
  obtain ⟨r, rfl⟩ := hq
  have hr : 1 ≤ r := by omega
  exact ⟨r - 1, by omega⟩

lemma odd_three : Odd 3 := ⟨1, rfl⟩

lemma odd_triality_factor {p : ℕ} (hpodd : Odd p) :
    Odd (p ^ 8 + p ^ 4 + 1) :=
  ((hpodd.pow (n := 8)).add_odd (hpodd.pow (n := 4))).add_one

theorem odd_two_pow_cube_add_one {a : ℕ} (ha : 1 ≤ a) : Odd ((2 ^ a) ^ 3 + 1) := by
  have he : Even ((2 ^ a) ^ 3) := by
    rw [← pow_mul]
    exact Nat.even_pow.mpr ⟨even_two, by positivity⟩
  exact he.add_one

theorem odd_two_pow_sub_one_add_one {k : ℕ} (hk : 1 ≤ k) : Odd (2 ^ k - 1) ∧ Odd (2 ^ k + 1) := by
  have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  exact ⟨Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr (by omega)⟩

lemma pow_mod_three_of_odd {a m : ℕ} (ha : a % 3 = 2) (hm : Odd m) :
    a ^ m % 3 = 2 := by
  rw [Nat.pow_mod, ha]
  obtain ⟨n, rfl⟩ := hm
  rw [pow_succ, pow_mul]
  have h4 : ((2 : ℕ) ^ 2) ^ n % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [Nat.mul_mod, h4]

theorem pow_of_odd_of_sq {V : Type*} [CommGroup V] {v : V} (hv : v ^ 2 = 1)
    {n : ℕ} (hn : Odd n) : v ^ n = v := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_succ]
  rw [show v ^ (2 * k) = (v ^ 2) ^ k by rw [pow_mul]]
  rw [hv, one_pow, one_mul]

lemma qTwoPTB_odd_pow_involution {G : Type} [Group G] {r : G} (hr : r ^ 2 = 1)
    {k : ℕ} (hk : Odd k) : r ^ k = r := by
  obtain ⟨j, rfl⟩ := hk
  rw [pow_succ, pow_mul, hr, one_pow, one_mul]

theorem qdti_seven_le {p f : ℕ} (hpodd : Odd p) (hq : 5 < p ^ f) : 7 ≤ p ^ f := by
  obtain ⟨k, hk⟩ := hpodd.pow (n := f)
  omega

theorem s16t3_odd_pow_sub_one {q k : ℕ} (hq : Even q) (hq1 : 1 ≤ q) (hk : 1 ≤ k) :
    Odd (q ^ k - 1) :=
  Nat.Even.sub_odd (Nat.one_le_pow _ _ hq1) ((Nat.even_pow' (by omega)).mpr hq) odd_one

theorem sp4Arith_odd_add_one {k j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) :
    Odd ((2 ^ k) ^ j + 1) := by
  have hk2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have h2 : 2 ∣ (2 ^ k) ^ j := dvd_pow hk2 hj
  exact Nat.odd_iff.mpr (by omega)

theorem sp4Arith_odd_sub_one {k j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) :
    Odd ((2 ^ k) ^ j - 1) := by
  have hk2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have h2 : 2 ∣ (2 ^ k) ^ j := dvd_pow hk2 hj
  have hpos : 0 < (2 ^ k) ^ j := by positivity
  exact Nat.odd_iff.mpr (by omega)

theorem sq_mod_four_of_odd {x : ℕ} (hx : Odd x) : x ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  ring_nf
  omega

theorem toNat_pow_odd (x i : ℕ) (hi : Odd i) :
    (((x : ℤ) ^ i) - (-1 : ℤ) ^ i).toNat = x ^ i + 1 := by
  have hcast : ((x : ℤ) ^ i - (-1 : ℤ) ^ i) = ((x ^ i + 1 : ℕ) : ℤ) := by
    rw [hi.neg_one_pow]; push_cast; ring
  rw [hcast, Int.toNat_natCast]

theorem u43_eq_one_of_odd_dvd_eight {n : ℕ} (ho : Odd n) (h : n ∣ 8) : n = 1 := by
  have h2 : Nat.Coprime n 2 := ho.coprime_two_right
  have hcop : Nat.Coprime n 8 := by
    have := h2.pow_right 3
    simpa using this
  have h1 : n ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using h)
  exact Nat.dvd_one.mp h1

theorem uc22ine229_ne_two {s r : ℕ} (hs : Odd s) (hrs : r ∣ 2 ^ s - 1) : r ≠ 2 := by
  rintro rfl
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Odd 0) hs
  have h2 : 2 ∣ 2 ^ s := dvd_pow_self 2 hs0
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  omega

theorem ys03_two_pow_mod_three (f : ℕ) :
    (Even f ∧ 2 ^ f % 3 = 1) ∨ (Odd f ∧ 2 ^ f % 3 = 2) := by
  induction f with
  | zero => exact Or.inl ⟨⟨0, by norm_num⟩, by norm_num⟩
  | succ n ih =>
    rcases ih with ⟨he, hm⟩ | ⟨ho, hm⟩
    · right
      refine ⟨he.add_one, ?_⟩
      rw [pow_succ]
      omega
    · left
      refine ⟨ho.add_one, ?_⟩
      rw [pow_succ]
      omega

section

open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
theorem pow_odd_eq_self_W (hW : ∀ w : W, w * w = 1) {n : ℕ} (hn : Odd n) (w : W) :
    w ^ n = w := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_succ, pow_mul, sq, hW, one_pow, one_mul]

end

section

variable {G : Type} [Group G]

theorem eq_one_of_two_of_odd {g : G} {k m : ℕ} (h1 : g ^ 2 ^ k = 1) (hm : Odd m)
    (h2 : g ^ m = 1) : g = 1 := by
  have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hm)
  have hd : orderOf g ∣ Nat.gcd (2 ^ k) m :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  rw [hcop, Nat.dvd_one, orderOf_eq_one_iff] at hd
  exact hd

end

end

end CFSG

end

namespace CFSG.Quasithin.S153L

public theorem ksOrd_gcd_three_add {n : ℕ} (hodd : Odd n) : Nat.gcd 3 (2 ^ n + 1) = 3 :=
  Nat.gcd_eq_left (three_dvd_two_pow_add_one hodd)

end CFSG.Quasithin.S153L

namespace CFSG.Quasithin.A318Excl

public theorem two_adic_aux {t j A W : ℕ} (hA : Odd A) (ht : 1 ≤ t)
    (hW : W = t ^ 2 * (t + 1) ∨ W = t * (t + 1) ^ 2) (h : 2 ^ (j + 3) ∣ A * (8 * W)) :
    2 ^ (j + 2) ≤ (2 * t + 2) ^ 2 := by
  have hcop : Nat.Coprime (2 ^ (j + 3)) A :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hA)
  have h1 : 2 ^ (j + 3) ∣ 8 * W := hcop.dvd_of_dvd_mul_left h
  have h2 : 2 ^ j ∣ W := by
    have : 8 * 2 ^ j ∣ 8 * W := by
      have e : 2 ^ (j + 3) = 8 * 2 ^ j := by rw [pow_add]; ring
      rwa [e] at h1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
  have hjpos : 0 < 2 ^ j := by positivity
  have e4 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
  rcases Nat.even_or_odd t with he | ho
  ·
    have hodd : Odd (t + 1) := he.add_one
    have hc1 : Nat.Coprime (2 ^ j) (t + 1) := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)
    have hc2 : Nat.Coprime (2 ^ j) ((t + 1) ^ 2) := Nat.Coprime.pow_right _ hc1
    rcases hW with rfl | rfl
    · have h3 : 2 ^ j ∣ t ^ 2 := hc1.dvd_of_dvd_mul_right h2
      have h4 : 2 ^ j ≤ t ^ 2 := Nat.le_of_dvd (by positivity) h3
      rw [e4]
      nlinarith
    · have h3 : 2 ^ j ∣ t := hc2.dvd_of_dvd_mul_right h2
      have h4 : 2 ^ j ≤ t := Nat.le_of_dvd (by omega) h3
      rw [e4]
      nlinarith
  ·
    have hc1 : Nat.Coprime (2 ^ j) t := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ho)
    have hc2 : Nat.Coprime (2 ^ j) (t ^ 2) := Nat.Coprime.pow_right _ hc1
    rcases hW with rfl | rfl
    · have h3 : 2 ^ j ∣ t + 1 := hc2.dvd_of_dvd_mul_left h2
      have h4 : 2 ^ j ≤ t + 1 := Nat.le_of_dvd (by omega) h3
      rw [e4]
      nlinarith
    · have h3 : 2 ^ j ∣ (t + 1) ^ 2 := hc1.dvd_of_dvd_mul_left h2
      have h4 : 2 ^ j ≤ (t + 1) ^ 2 := Nat.le_of_dvd (by positivity) h3
      rw [e4]
      nlinarith

end CFSG.Quasithin.A318Excl

namespace CFSG.Quasithin.S1421QA20

public theorem odd_N_plus_bound {t j d T : ℕ} (ht : 1 ≤ t) (hT : 2 ^ (j + 3) ∣ T)
    (h : (2 * t + 1) ^ 3 * (((2 * t + 1) ^ 2 - 1) * ((2 * t + 1) ^ 3 - 1)) = d * T) :
    2 ^ (j + 2) ≤ (2 * t + 2) ^ 2 := by
  have e1 : (2 * t + 1) ^ 2 - 1 = 4 * t * (t + 1) := by
    apply Nat.sub_eq_of_eq_add; ring
  have e2 : (2 * t + 1) ^ 3 - 1 = 2 * t * ((2 * t + 1) ^ 2 + (2 * t + 1) + 1) := by
    apply Nat.sub_eq_of_eq_add; ring
  have hA : Odd ((2 * t + 1) ^ 3 * ((2 * t + 1) ^ 2 + (2 * t + 1) + 1)) := by
    refine Odd.mul (Odd.pow ⟨t, rfl⟩) ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hN : 2 ^ (j + 3) ∣ ((2 * t + 1) ^ 3 * ((2 * t + 1) ^ 2 + (2 * t + 1) + 1)) *
      (8 * (t ^ 2 * (t + 1))) := by
    have : ((2 * t + 1) ^ 3 * ((2 * t + 1) ^ 2 + (2 * t + 1) + 1)) * (8 * (t ^ 2 * (t + 1))) =
        d * T := by
      rw [← h, e1, e2]; ring
    rw [this]
    exact Dvd.dvd.mul_left hT d
  exact A318Excl.two_adic_aux hA ht (Or.inl rfl) hN

end CFSG.Quasithin.S1421QA20

namespace CFSG.Quasithin.S1421QA20

public theorem odd_N_minus_bound {t j d T : ℕ} (ht : 1 ≤ t) (hT : 2 ^ (j + 3) ∣ T)
    (h : (2 * t + 1) ^ 3 * (((2 * t + 1) ^ 2 - 1) * ((2 * t + 1) ^ 3 + 1)) = d * T) :
    2 ^ (j + 2) ≤ (2 * t + 2) ^ 2 := by
  have e1 : (2 * t + 1) ^ 2 - 1 = 4 * t * (t + 1) := by
    apply Nat.sub_eq_of_eq_add; ring
  have hA : Odd ((2 * t + 1) ^ 3 * (4 * t ^ 2 + 2 * t + 1)) := by
    refine Odd.mul (Odd.pow ⟨t, rfl⟩) ⟨2 * t ^ 2 + t, by ring⟩
  have hN : 2 ^ (j + 3) ∣ ((2 * t + 1) ^ 3 * (4 * t ^ 2 + 2 * t + 1)) *
      (8 * (t * (t + 1) ^ 2)) := by
    have : ((2 * t + 1) ^ 3 * (4 * t ^ 2 + 2 * t + 1)) * (8 * (t * (t + 1) ^ 2)) =
        d * T := by
      rw [← h, e1]; ring
    rw [this]
    exact Dvd.dvd.mul_left hT d
  exact A318Excl.two_adic_aux hA ht (Or.inr rfl) hN

end CFSG.Quasithin.S1421QA20

namespace CFSG

public theorem pow_mod_three_of_even {p k : ℕ} (hp : p % 3 = 2) (hk : Even k) : p ^ k % 3 = 1 := by
  obtain ⟨i, rfl⟩ := hk
  rw [← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod p 2 3, hp]
  norm_num

end CFSG
