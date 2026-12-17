module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Simproc.Factors
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Int.Pow
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Lean.Elab.Tactic.Omega.MinNatAbs
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.NumberTheory.Fermat
public import Mathlib.NumberTheory.Multiplicity

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.Prime.Defs`

Lemmas about notions from `Mathlib.Data.Nat.Prime.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem E7_p_eq_five_or_seven {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp7 : ¬ 7 < p) :
    p = 5 ∨ p = 7 := by
  have : p ≤ 7 := by omega
  interval_cases p <;> first | omega | (exfalso; revert hp; norm_num)

theorem burnsideA315y_not_dvd_pow_sub_one {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) : ¬ p ∣ p ^ f - 1 := by
  intro h
  have h1 : p ∣ p ^ f := dvd_pow_self p (by omega)
  have := Nat.dvd_sub h1 h
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.pos)] at this
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one this)

theorem burnsideI2BN_not_dvd_sub_one {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) (hdvd : p ∣ M) :
    ¬ p ∣ M - 1 := by
  intro h
  have h2 := Nat.dvd_sub hdvd h
  rw [Nat.sub_sub_self hM] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

theorem contra_one {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ 1) : False :=
  hℓ.not_dvd_one h

theorem crossExc_not_dvd_two_pow_mul_three_pow {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (a b : ℕ) :
    ¬ p ∣ 2 ^ a * 3 ^ b := fun h => by
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)
    omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)
    omega

theorem dvd_of_dvd_two_mul {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ 2 * f) : p ∣ f :=
  ((Nat.Prime.dvd_mul hp).1 h).resolve_left fun h2 =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)

theorem dvd_pow_pred_sub_one {p q : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) :
    p ∣ q ^ (p - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hq0 : (q : ZMod p) ≠ 0 := fun h => hpq ((ZMod.natCast_eq_zero_iff q p).1 h)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h => hpq (h ▸ dvd_zero p)
  have h1 : 1 ≤ q ^ (p - 1) := Nat.one_le_pow _ _ hq1
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow,
    ZMod.pow_card_sub_one_eq_one hq0, Nat.cast_one, sub_self]

theorem dvd_sub_one_of_dvd_pow_sub_one {p q : ℕ} (hp : p.Prime) (hq : 1 ≤ q)
    (h : p ∣ q ^ p - 1) : p ∣ q - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hq), Nat.cast_pow, ZMod.pow_card] at h
  rwa [Nat.cast_sub hq]

theorem dvd_succ_of_dvd_pow_succ {p q : ℕ} (hp : p.Prime) (h : p ∣ q ^ p + 1) : p ∣ q + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  push_cast at h ⊢
  rwa [ZMod.pow_card] at h

theorem eleven_le {p : ℕ} (hp : p.Prime) (h5 : p ^ 2 % 5 = 1) (h8 : p % 8 = 3 ∨ p % 8 = 5) :
    11 ≤ p := by
  by_contra h
  push Not at h
  interval_cases p <;> omega

theorem eleven_le_of_mod_five {p : ℕ} (hp : p.Prime) (h5 : p % 5 = 1 ∨ p % 5 = 4) : 11 ≤ p := by
  by_contra h
  interval_cases p <;> simp_all <;> norm_num at hp

theorem eleven_le_of_prime_of_seven_le {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h : p ≠ 7) :
    11 ≤ p := by
  by_contra hlt
  push Not at hlt
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)

theorem eq_of_pow_eq_nine {p f : ℕ} (hp : p.Prime) (h : p ^ f = 9) :
    p = 3 ∧ f = 2 := by
  have h3 : 3 ∣ p ^ f := by rw [h]; norm_num
  have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow h3)).symm
  refine ⟨hp3, ?_⟩
  rw [hp3, show (9 : ℕ) = 3 ^ 2 by norm_num] at h
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h

theorem eq_of_pow_eq_prime {p f q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ^ f = q) :
    p = q ∧ f = 1 := by
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero] at h
    exact hq.one_lt.ne h
  have hpq : p ∣ q := h ▸ dvd_pow_self p hf
  have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 hpq
  subst hpq'
  exact ⟨rfl, Nat.pow_right_injective hp.two_le (show p ^ f = p ^ 1 by rw [h, pow_one])⟩

theorem eq_of_pow_eq_two {p k : ℕ} (hp : p.Prime) (h : p ^ k = 2) : p = 2 ∧ k = 1 := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp at h
  have hp2 : p = 2 := by
    have h2 : p ∣ 2 := by
      rw [← h]
      exact dvd_pow_self p hk
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  subst hp2
  exact ⟨rfl, Nat.pow_right_injective le_rfl (h.trans (by norm_num))⟩

theorem eq_of_prime_dvd_pow {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q ^ k) :
    p = q :=
  (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

theorem eq_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ fs : List (ℕ × ℕ), (∀ f ∈ fs, f.1.Prime) → q ∣ (fs.map fun f => f.1 ^ f.2).prod →
      ∃ f ∈ fs, q = f.1
  | [], _, h => absurd (Nat.eq_one_of_dvd_one (by simpa using h)) hq.ne_one
  | f :: fs, hp, h => by
    rw [List.map_cons, List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h | h
    · exact ⟨f, List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hq (hp f List.mem_cons_self)).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨g, hg, rfl⟩ :=
        eq_of_prime_dvd_prod hq fs (fun g hg => hp g (List.mem_cons_of_mem _ hg)) h
      exact ⟨g, List.mem_cons_of_mem _ hg, rfl⟩

theorem eq_one_of_coprime_prime_pows {Y : Type*} [Group Y] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) {c : Y} {k j : ℕ} (h1 : c ^ p ^ k = 1) (h2 : c ^ q ^ j = 1) :
    c = 1 := by
  have hcop : Nat.Coprime (p ^ k) (q ^ j) := ((Nat.coprime_primes hp hq).2 hpq).pow k j
  have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  rw [hcop.gcd_eq_one] at h
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h)

theorem eq_one_of_pow_eq_one_of_pow_two_pow {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {g : G} (hgp : g ^ p = 1) {k : ℕ} (hgk : g ^ (2 ^ k) = 1) : g = 1 := by
  have h2 : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one hgp
  rcases (Nat.dvd_prime hp).mp h2 with h3 | h3
  · exact orderOf_eq_one_iff.mp h3
  · exfalso
    have h4 : p ∣ 2 ^ k := h3 ▸ orderOf_dvd_of_pow_eq_one hgk
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4))

theorem eq_one_of_pow_two_of_pow_prime {M : Type*} [Group M] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {x : M} (hx2 : x ^ 2 = 1) (hxp : x ^ p = 1) : x = 1 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  rw [hk, pow_succ, pow_mul, hx2, one_pow, one_mul] at hxp
  exact hxp

theorem eq_one_of_two_elt_p_elt {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {x : G} (h2 : ∃ k : ℕ, x ^ (2 ^ k) = 1) (hp' : ∃ k : ℕ, x ^ (p ^ k) = 1) :
    x = 1 := by
  obtain ⟨k, hk⟩ := h2
  obtain ⟨j, hj⟩ := hp'
  have hcop : Nat.Coprime (2 ^ k) (p ^ j) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hk)
    (orderOf_dvd_of_pow_eq_one hj))

theorem eq_one_of_two_pow_of_exp {G : Type*} [Group G] {z : G} {p k : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hz : z ^ p = 1) (hk : z ^ 2 ^ k = 1) : z = 1 := by
  have hcop : Nat.Coprime p (2 ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  have := pow_gcd_eq_one.mpr ⟨hz, hk⟩
  rwa [hcop.gcd_eq_one, pow_one] at this

theorem eq_or_dvd_of_dvd_pow_mul {d q e m : ℕ} (hd : d.Prime) (hq : q.Prime)
    (h : d ∣ q ^ e * m) : d = q ∨ d ∣ m := by
  rcases hd.dvd_mul.1 h with h1 | h1
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hd hq).1 (hd.dvd_of_dvd_pow h1))
  · exact Or.inr h1

theorem eq_three_of_lt_five {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f)
    (h : p ^ f < 5) : p = 3 ∧ f = 1 := by
  have hp5 : p < 5 := lt_of_le_of_lt (Nat.le_self_pow (by omega) p) h
  have hp3 : p = 3 := by
    have h2 := hp.two_le
    interval_cases p
    · exact absurd rfl hp2
    · rfl
    · exact absurd hp (by norm_num)
  subst hp3
  refine ⟨rfl, ?_⟩
  by_contra hne
  have h9 : 3 ^ 2 ≤ 3 ^ f := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem eq_three_of_pow {p f : ℕ} (hp : p.Prime) (hq : p ^ f = 3) : p = 3 ∧ f = 1 := by
  have hf : f ≠ 0 := by
    rintro rfl
    norm_num at hq
  have hp3 : p = 3 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hq ▸ dvd_pow_self p hf)
  subst hp3
  exact ⟨rfl, Nat.pow_right_injective (by norm_num) (hq.trans (pow_one 3).symm)⟩

theorem eq_three_of_pow_eq_three {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (h : p ^ f = 3) :
    p = 3 ∧ f = 1 := by
  have hdvd : p ∣ 3 := h ▸ dvd_pow_self p (by omega)
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hdvd
  subst hp3
  exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by simpa using h)⟩

theorem eq_three_of_pow_lt_four {r f : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hf : 1 ≤ f)
    (h : r ^ f < 4) : r = 3 ∧ f = 1 := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hrf : r ≤ r ^ f := Nat.le_self_pow (by omega) r
  have hr' : r = 3 := by omega
  subst hr'
  refine ⟨rfl, ?_⟩
  by_contra hf1
  have : 3 ^ 2 ≤ 3 ^ f := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem eq_three_of_sq_dvd_20160 {f : ℕ} (hf : f.Prime) (hf2 : f ≠ 2) (h : f ^ 2 ∣ 20160) :
    f = 3 := by
  have hle : f ≤ 141 := by nlinarith [Nat.le_of_dvd (by norm_num) h]
  interval_cases f <;> first | omega | (exfalso; norm_num at hf)

theorem eq_three_of_sq_dvd_360 {f : ℕ} (hf : f.Prime) (hf2 : f ≠ 2) (h : f ^ 2 ∣ 360) :
    f = 3 := by
  have hle : f ≤ 18 := by nlinarith [Nat.le_of_dvd (by norm_num) h]
  interval_cases f <;> first | omega | (exfalso; norm_num at hf)

theorem exists_odd_prime_dvd_of_ne_two_pow {m : ℕ} (hm : m ≠ 0) (h : ∀ a : ℕ, m ≠ 2 ^ a) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ m := by
  by_contra hcon
  push Not at hcon
  exact h _ (Nat.eq_prime_pow_of_unique_prime_dvd hm fun {d} hd hdm =>
    by_contra fun hd2 => hcon d hd hd2 hdm)

theorem exists_odd_prime_dvd_two_pow_sub_one {f : ℕ} (hf : 2 ≤ f) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ 2 ^ f - 1 := by
  have h4 : 4 ≤ 2 ^ f := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show 2 ^ f - 1 ≠ 1 by omega)
  refine ⟨r, hr, ?_, hrd⟩
  rintro rfl
  have h2 : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
  omega

theorem exists_prime_dvd_two_pow_sub_one {n : ℕ} (hn : 3 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n - 1 ∧ p ≠ 2 ∧ p ≠ 3 := by
  have h8 : 8 ∣ 2 ^ n := by
    have : 2 ^ 3 ∣ 2 ^ n := Nat.pow_dvd_pow 2 hn
    simpa using this
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hm7 : (2 ^ n - 1) % 8 = 7 := by omega
  by_contra hcon
  push Not at hcon
  have hm0 : 2 ^ n - 1 ≠ 0 := by omega
  have hall : ∀ {d : ℕ}, d.Prime → d ∣ 2 ^ n - 1 → d = 3 := by
    intro d hd hdm
    refine hcon d hd hdm ?_
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hdm
    omega
  have heq := Nat.eq_prime_pow_of_unique_prime_dvd hm0 hall
  have h3 : ∀ k : ℕ, 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
    intro k
    induction k with
    | zero => left; rfl
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> norm_num
  rcases h3 (2 ^ n - 1).primeFactorsList.length with h | h <;> rw [← heq] at h <;> omega

theorem exists_prime_dvd_two_pow_sub_one_ne_three {n : ℕ} (hn : 3 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n - 1 ∧ p ≠ 3 := by
  by_contra hall
  push Not at hall
  have hpos : 2 ^ n - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
    omega
  obtain ⟨k, h3⟩ : ∃ k : ℕ, 2 ^ n - 1 = 3 ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hpos fun hp hd => hall _ hp hd⟩
  have h8 : (2 ^ n - 1) % 8 = 7 := by
    have : 2 ^ n = 8 * 2 ^ (n - 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_cancel' hn]
    have h1 : 1 ≤ 2 ^ (n - 3) := Nat.one_le_two_pow
    omega
  have h9 : ∀ j : ℕ, 3 ^ j % 8 = 1 ∨ 3 ^ j % 8 = 3 := by
    intro j
    induction j with
    | zero => left; rfl
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> simp
  rw [h3] at h8
  rcases h9 k with h | h <;> omega

theorem exists_prime_gt_three_dvd_sq_sub_one {f : ℕ} (hf : 2 ≤ f) :
    ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ (2 ^ f) ^ 2 - 1 := by
  set q := 2 ^ f with hqdef
  have hq4 : 4 ≤ q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  have h3q : ¬ 3 ∣ q := fun h => by
    have := Nat.prime_three.dvd_of_dvd_pow h
    omega
  have hq2 : 2 ∣ q := dvd_pow_self 2 (by omega)
  have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  have key : ∀ m : ℕ, m ∣ q ^ 2 - 1 → 1 < m → ¬ 2 ∣ m → ¬ 3 ∣ m →
      ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ q ^ 2 - 1 := by
    intro m hm hm1 hm2 hm3
    obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact hm2 hrm
    have hr3 : r ≠ 3 := by
      rintro rfl
      exact hm3 hrm
    have := hr.two_le
    exact ⟨r, hr, by omega, hrm.trans hm⟩
  rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with h | h
  · exact key (q + 1) (hfac ▸ dvd_mul_left _ _) (by omega) (by omega) (by omega)
  · exact key (q - 1) (hfac ▸ dvd_mul_right _ _) (by omega) (by omega) (by omega)

theorem exists_prime_gt_three_dvd_two_pow_sub_one {f : ℕ} (hf : 3 ≤ f) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ 2 ^ f - 1 := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < 2 ^ (f - 3) := by positivity
  have h8 : 2 ^ f = 8 * 2 ^ (f - 3) := by
    rw [show f = (f - 3) + 3 by omega, pow_add]
    simp; ring
  have hodd : ¬ 2 ∣ 2 ^ f - 1 := by omega
  have hne : 2 ^ f - 1 ≠ 0 := by omega
  have h3 : ∀ {d : ℕ}, d.Prime → d ∣ 2 ^ f - 1 → d = 3 := by
    intro d hd hdvd
    have hle : d ≤ 3 := by
      by_contra h
      exact hcon d hd (by omega) hdvd
    have h2 := hd.two_le
    interval_cases d
    · exact absurd hdvd hodd
    · rfl
  have heq := Nat.eq_prime_pow_of_unique_prime_dvd hne h3
  have hmod : ∀ a : ℕ, 3 ^ a % 8 = 1 ∨ 3 ^ a % 8 = 3 := by
    intro a
    induction a with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 2 ^ f - 1 = 3 ^ a := ⟨_, heq⟩
  have hm := hmod a
  omega

theorem exists_prime_ne_five_dvd_two_pow_sub_one {f : ℕ} (hf : 2 ≤ f) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ 2 ^ f - 1 := by
  rcases Nat.even_or_odd f with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨3, Nat.prime_three, by norm_num, by norm_num, ?_⟩
    have h : 2 ^ f = 4 ^ k := by
      rw [hk, ← two_mul, pow_mul]
      norm_num
    have h3 : 3 ∣ 4 ^ k - 1 := by
      have := Nat.sub_dvd_pow_sub_pow 4 1 k
      simpa only [one_pow] using this
    rw [h]
    exact h3
  · have hne : 2 ^ f - 1 ≠ 1 := by
      have : 8 ≤ 2 ^ f := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
    have hodd : (2 ^ f - 1) % 2 = 1 := by
      have : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
      have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
      omega
    have hr2 : r ≠ 2 := by
      rintro rfl
      omega
    refine ⟨r, hr, hr2, ?_, hrd⟩
    rintro rfl
    have h4 : ∀ j : ℕ, 4 ^ j % 5 = 1 ∨ 4 ^ j % 5 = 4 := by
      intro j
      induction j with
      | zero => left; rfl
      | succ j ih =>
        rcases ih with h | h <;> [right; left] <;> omega
    have h2f : 2 ^ f = 2 * 4 ^ k := by
      rw [hk, pow_succ, pow_mul]
      norm_num
      ring
    have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
    have := h4 k
    omega

theorem factor_exponents {n : ℕ} (hn : n ≠ 0) (h : ∀ r : ℕ, r.Prime → r ∣ n → r = 2 ∨ r = 3) :
    ∃ a b : ℕ, n = 2 ^ a * 3 ^ b := by
  obtain ⟨a, m, hm2, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by norm_num)
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hnm
    exact hn hnm
  obtain ⟨b, m', hm3, hmm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by norm_num)
  have hm1 : m' = 1 := by
    by_contra hne
    have hp : (Nat.minFac m').Prime := Nat.minFac_prime hne
    have hdvd : Nat.minFac m' ∣ n := by
      rw [hnm, hmm]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Nat.minFac_dvd m') _) _
    rcases h _ hp hdvd with h2 | h3
    · apply hm2
      rw [hmm]
      exact Dvd.dvd.mul_left (h2 ▸ Nat.minFac_dvd m') _
    · apply hm3
      exact h3 ▸ Nat.minFac_dvd m'
  exact ⟨a, b, by rw [hnm, hmm, hm1, mul_one]⟩

theorem five_le_of_prime {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : 5 ≤ p := by
  have h4 : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  omega

theorem five_le_pow {ℓ f : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) (hf : 1 ≤ f) :
    5 ≤ ℓ ^ f := by
  have h4 : ℓ ≠ 4 := fun h => by
    rw [h] at hℓ
    norm_num at hℓ
  have h5 : 5 ≤ ℓ := by
    have := hℓ.two_le
    omega
  calc 5 ≤ ℓ := h5
    _ = ℓ ^ 1 := (pow_one ℓ).symm
    _ ≤ ℓ ^ f := Nat.pow_le_pow_right hℓ.pos hf

theorem five_le_pow_of_ne_three {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f) (h3 : p ^ f ≠ 3) :
    5 ≤ p ^ f := by
  obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow (n := f)
  have hle : p ≤ p ^ f := Nat.le_self_pow (by omega) p
  have := hp.two_le
  omega

theorem five_le_pow_of_ne_three_one {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f)
    (h3 : ¬ (p = 3 ∧ f = 1)) : 5 ≤ p ^ f := by
  by_cases hp5 : 5 ≤ p
  · exact hp5.trans (Nat.le_self_pow (by omega) p)
  · have hp3 : p = 3 := by
      have h2 := hp.two_le
      have h4 : p ≤ 4 := by omega
      interval_cases p
      · exact absurd rfl hp2
      · rfl
      · exact absurd hp (by norm_num)
    subst hp3
    have hf2 : 2 ≤ f := by
      by_contra hf2
      exact h3 ⟨rfl, by omega⟩
    calc 5 ≤ 3 ^ 2 := by norm_num
      _ ≤ 3 ^ f := Nat.pow_le_pow_right (by norm_num) hf2

theorem four_le_pow_of_two_le {ℓ f : ℕ} (hℓ : ℓ.Prime) (hf : 2 ≤ f) : 4 ≤ ℓ ^ f :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
    _ ≤ ℓ ^ f := Nat.pow_le_pow_left hℓ.two_le f

theorem ggDvd_two_pow_sub_one_iff {p n : ℕ} (hp : p.Prime) (hn : p ∣ n) :
    p ∣ 2 ^ n - 1 ↔ p ∣ 2 ^ (n / p) - 1 := by
  have := Fact.mk hp
  obtain ⟨m, rfl⟩ := hn
  rw [Nat.mul_div_cancel_left m hp.pos, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub Nat.one_le_two_pow]
  have key : (2 : ZMod p) ^ (p * m) = (2 : ZMod p) ^ m := by
    rw [mul_comm, pow_mul, ZMod.pow_card]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, key]

theorem ggTor_not_dvd_small {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {d : ℤ}
    (hd : d = 1 ∨ d = 2 ∨ d = 4) : ¬ (p : ℤ) ∣ d := by
  rintro h
  have h4 : (p : ℤ) ∣ 4 := by
    rcases hd with rfl | rfl | rfl
    · exact h.trans (by norm_num)
    · exact h.trans (by norm_num)
    · exact h
  have h4' : p ∣ 2 * 2 := by exact_mod_cast h4
  rcases hp.dvd_mul.1 h4' with h2 | h2 <;>
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)

theorem instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem le_seven_of_dvd {r a b c d : ℕ} (hr : r.Prime) (h : r ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    r ≤ 7 := by
  rcases (Nat.Prime.dvd_mul hr).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
      · have := Nat.le_of_dvd (by norm_num) (hr.dvd_of_dvd_pow h); omega
      · have := Nat.le_of_dvd (by norm_num) (hr.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hr.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by norm_num) (hr.dvd_of_dvd_pow h); omega

theorem mem_of_prime_dvd_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, (∀ q ∈ l, q.Prime) → p ∣ l.prod → p ∈ l
  | [], _, h => absurd (Nat.dvd_one.1 h) hp.one_lt.ne'
  | q :: l, hl, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hp (hl q List.mem_cons_self)).1 h1]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _
        (mem_of_prime_dvd_prod hp l (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h1)

theorem mem_of_prime_dvd_prod_pow {p : ℕ} (hp : p.Prime) :
    ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1.Prime) → p ∣ (l.map fun x => x.1 ^ x.2).prod →
      p ∈ l.map Prod.fst
  | [], _, h => absurd (Nat.dvd_one.mp h) hp.one_lt.ne'
  | (q, e) :: l, hl, h => by
    rw [List.map_cons, List.prod_cons] at h
    rw [List.map_cons, List.mem_cons]
    rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hl _ (by simp))).1
        (hp.dvd_of_dvd_pow h1))
    · exact Or.inr (mem_of_prime_dvd_prod_pow hp l (fun x hx => hl x (by simp [hx])) h1)

theorem mod_three_of_prime {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : p % 3 = 1 ∨ p % 3 = 2 := by
  have h0 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  omega

theorem not_cube_dvd_20160 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ^ 3 ∣ 20160 := by
  intro h
  have hle : p ^ 3 ≤ 20160 := Nat.le_of_dvd (by norm_num) h
  have hp27 : p ≤ 27 := by
    by_contra hlt
    push Not at hlt
    have : 28 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hlt 3
    omega
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)

theorem not_dvd_both {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h₁ : p ∣ 2 ^ n - 1)
    (h₂ : p ∣ 2 ^ n + 1) : False := by
  have h := Nat.dvd_sub h₂ h₁
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [show 2 ^ n + 1 - (2 ^ n - 1) = 2 by omega] at h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)

theorem not_dvd_forty_eight_of_three_lt {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) : ¬ r ∣ 48 := by
  intro h
  have hle : r ≤ 48 := Nat.le_of_dvd (by norm_num) h
  interval_cases r <;> revert hr h <;> norm_num

theorem not_dvd_of_dvd_twelve {p x : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hx : x ∣ 12) : ¬ p ∣ x := by
  intro h
  have h12 : p ∣ 12 := h.trans hx
  have hle : p ≤ 12 := Nat.le_of_dvd (by norm_num) h12
  interval_cases p <;> first | omega | (norm_num at hp)

theorem not_dvd_pow_add_one {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) : ¬ p ∣ p ^ f + 1 := by
  intro h
  have h1 : p ∣ p ^ f := dvd_pow_self p (by omega)
  exact hp.not_dvd_one ((Nat.dvd_add_right h1).mp h)

theorem not_dvd_pred_of_dvd_succ {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : 1 ≤ q)
    (hdvd : p ∣ q + 1) : ¬ p ∣ q - 1 := by
  intro h
  have h2 : p ∣ q + 1 - (q - 1) := Nat.dvd_sub hdvd h
  rw [show q + 1 - (q - 1) = 2 by omega] at h2
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)

theorem not_dvd_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : ¬ p ∣ 6 := by
  intro h
  have h6 := Nat.le_of_dvd (by norm_num) h
  interval_cases p
  · omega
  · norm_num at hp

theorem not_dvd_sq_sub_one {p q : ℕ} (hp : p.Prime) (_hq : 1 ≤ q)
    (h1 : ¬ p ∣ q - 1) (h2 : ¬ p ∣ q + 1) : ¬ p ∣ q ^ 2 - 1 := by
  intro h
  have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    rw [show q ^ 2 - 1 = q ^ 2 - 1 ^ 2 from rfl, sq_tsub_sq]
    ring
  rw [hfac] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
  · exact h1 h'
  · exact h2 h'

theorem not_dvd_twelve_of_five_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : ¬ p ∣ 12 := by
  intro hd
  have hle := Nat.le_of_dvd (by norm_num) hd
  interval_cases p <;> revert hp hd <;> decide

theorem not_dvd_two_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) : ¬ p ∣ 2 ^ m := fun h' =>
  hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h'))

theorem not_dvd_two_pow_add_one_of_dvd_sub {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ∣ 2 ^ n - 1) : ¬ p ∣ 2 ^ n + 1 := by
  intro h'
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e : 2 ^ n + 1 = (2 ^ n - 1) + 2 := by omega
  rw [e] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((Nat.dvd_add_right h).mp h'))

theorem not_dvd_two_pow_mul_three_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (a b : ℕ) :
    ¬ p ∣ 2 ^ a * 3 ^ b := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
  · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h))

theorem not_dvd_two_pow_of_five_le {p m : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : ¬ p ∣ 2 ^ m := fun h =>
  absurd (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)) (by omega)

theorem not_dvd_two_pow_sub_one {p : ℕ} (hp : p.Prime) : ¬ p ∣ 2 ^ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have h1 : ((2 ^ p - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, ZMod.pow_card,
    Nat.cast_one] at h1
  norm_num at h1

theorem not_pow_four_dvd_360 {p : ℕ} (hp : p.Prime) : ¬ p ^ 4 ∣ 360 := by
  intro h
  have hle : p ^ 4 ≤ 360 := Nat.le_of_dvd (by norm_num) h
  have hp5 : p ≤ 4 := by
    by_contra hlt
    have : 5 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have hp2 := hp.two_le
  interval_cases p <;> first | exact absurd h (by decide)

theorem not_prime_of_dvd_two {n : ℕ} (h2 : 2 ∣ n) (hn : 2 < n) : ¬ n.Prime := fun hp => by
  rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega

theorem not_prime_of_four_dvd {n : ℕ} (h : 4 ∣ n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 4 h with h1 | h1
  · norm_num at h1
  · rw [← h1] at hp
    norm_num at hp

theorem not_sq_dvd_120 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ^ 2 ∣ 120 := by
  intro hd
  have hle : p ^ 2 ≤ 120 := Nat.le_of_dvd (by norm_num) hd
  have : p ≤ 10 := by nlinarith
  interval_cases p <;> first | omega | (exfalso; revert hp; norm_num)

theorem not_sq_dvd_1440 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : ¬ p ^ 2 ∣ 1440 := by
  intro hd
  have hle : p ^ 2 ≤ 1440 := Nat.le_of_dvd (by norm_num) hd
  have : p ≤ 37 := by nlinarith
  interval_cases p <;> first | omega | (exfalso; revert hp; norm_num)

theorem not_sq_dvd_1512 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : ¬ p ^ 2 ∣ 1512 := by
  intro hd
  have hle : p ^ 2 ≤ 1512 := Nat.le_of_dvd (by norm_num) hd
  have : p ≤ 38 := by nlinarith
  interval_cases p <;> first | omega | (exfalso; revert hp; norm_num)

theorem not_sq_dvd_168 {f : ℕ} (hf : f.Prime) (hf2 : f ≠ 2) : ¬ f ^ 2 ∣ 168 := by
  intro h
  have hle : f ≤ 13 := by nlinarith [Nat.le_of_dvd (by norm_num) h]
  interval_cases f <;> first | omega | (exfalso; norm_num at hf)

theorem not_sq_dvd_20160 {p : ℕ} (hpp : p.Prime) (h5 : 5 ≤ p) : ¬ p ^ 2 ∣ 20160 := by
  intro hdvd
  have hle : p ^ 2 ≤ 20160 := Nat.le_of_dvd (by norm_num) hdvd
  have hp141 : p ≤ 141 := by nlinarith
  interval_cases p <;> norm_num at hpp <;> norm_num at hdvd

theorem not_sq_dvd_J1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ^ 2 ∣ 175560 := by
  intro h
  have hd : p ∣ 2 ^ 3 * (3 * (5 * (7 * (11 * 19)))) := by
    norm_num; exact (dvd_pow_self p two_ne_zero).trans h
  have key : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq hpq =>
    (Nat.prime_dvd_prime_iff_eq hp hq).1 hpq
  rcases hp.dvd_mul.1 hd with h2 | hd
  · exact hp2 (key 2 Nat.prime_two (hp.dvd_of_dvd_pow h2))
  rcases hp.dvd_mul.1 hd with h3 | hd
  · rw [key 3 Nat.prime_three h3] at h; norm_num at h
  rcases hp.dvd_mul.1 hd with h5 | hd
  · rw [key 5 (by norm_num) h5] at h; norm_num at h
  rcases hp.dvd_mul.1 hd with h7 | hd
  · rw [key 7 (by norm_num) h7] at h; norm_num at h
  rcases hp.dvd_mul.1 hd with h11 | h19
  · rw [key 11 (by norm_num) h11] at h; norm_num at h
  · rw [key 19 (by norm_num) h19] at h; norm_num at h

theorem not_sq_dvd_card_ON {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hp7 : p ≠ 7) :
    ¬ p ^ 2 ∣ 460815505920 := by
  intro hd
  have hpN : p ∣ 460815505920 := (dvd_pow_self p two_ne_zero).trans hd
  by_cases h5 : p = 5
  · subst h5; norm_num at hd
  by_cases h11 : p = 11
  · subst h11; norm_num at hd
  by_cases h19 : p = 19
  · subst h19; norm_num at hd
  by_cases h31 : p = 31
  · subst h31; norm_num at hd
  have hc : ∀ q : ℕ, q.Prime → q ≠ p → Nat.Coprime p q := fun q hq hqp =>
    (Nat.coprime_primes hp hq).mpr (Ne.symm hqp)
  have hcop : Nat.Coprime p (2 ^ 9 * 3 ^ 4 * 5 * 7 ^ 3 * 11 * 19 * 31) := by
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_) ?_) ?_) ?_)
      ?_
    · exact Nat.Coprime.pow_right _ (hc 2 Nat.prime_two (by omega))
    · exact Nat.Coprime.pow_right _ (hc 3 Nat.prime_three (by omega))
    · exact hc 5 (by norm_num) (Ne.symm h5)
    · exact Nat.Coprime.pow_right _ (hc 7 (by norm_num) (Ne.symm hp7))
    · exact hc 11 (by norm_num) (Ne.symm h11)
    · exact hc 19 (by norm_num) (Ne.symm h19)
    · exact hc 31 (by norm_num) (Ne.symm h31)
  have h1 := Nat.Coprime.eq_one_of_dvd hcop (by norm_num at hpN ⊢; exact hpN)
  exact hp.one_lt.ne' h1

theorem not_sq_dvd_card_tits {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) : ¬ p ^ 2 ∣ 17971200 := by
  intro h2
  have hp1 : p ∣ 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 := by
    rw [show (2 : ℕ) ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 = 17971200 by norm_num]
    exact (dvd_pow_self p two_ne_zero).trans h2
  have hp13 : p = 13 := by
    rcases (Nat.Prime.dvd_mul hp).1 hp1 with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
        · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)
          omega
        · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)
          omega
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)
        omega
    · exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
  subst hp13
  exact absurd h2 (by norm_num)

theorem not_sq_dvd_card_tits_of_ne {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) :
    ¬ p ^ 2 ∣ 17971200 := by
  intro h
  have hpd : p ∣ 17971200 := (dvd_pow_self p two_ne_zero).trans h
  have hN : (17971200 : ℕ) = 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 := by norm_num
  rw [hN] at hpd h
  rcases (Nat.Prime.dvd_mul hp).1 hpd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).1 h1 with h4 | h4
    · rcases (Nat.Prime.dvd_mul hp).1 h4 with h6 | h6
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h6))
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h6))
    · exact h5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 (hp.dvd_of_dvd_pow h4))
  · have h13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13)).1 h1
    subst h13
    norm_num at h

theorem not_sq_dvd_sixty {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ^ 2 ∣ 60 := by
  intro h
  have hle : p ^ 2 ≤ 60 := Nat.le_of_dvd (by norm_num) h
  have hp8 : p < 8 := by nlinarith
  interval_cases p <;> first | omega | exact absurd hp (by decide)

theorem not_three_dvd_pow {p f : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) : ¬ 3 ∣ p ^ f := fun h =>
  hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
    (Nat.prime_three.dvd_of_dvd_pow h)).symm

theorem not_three_dvd_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (k : ℕ) : ¬ 3 ∣ ℓ ^ k :=
  fun h => hℓ3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hℓ).1
    (Nat.prime_three.dvd_of_dvd_pow h)).symm

theorem odd_pow_mod_two {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p ^ f % 2 = 1 :=
  Nat.odd_iff.1 ((hp.odd_of_ne_two hp2).pow)

theorem odd_prime_pow_eq_three_or_five_le {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f) :
    (p = 3 ∧ f = 1) ∨ 5 ≤ p ^ f := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by norm_num)
  have hpf : p ≤ p ^ f := Nat.le_self_pow (by omega) p
  by_cases h3 : p = 3
  · subst h3
    rcases Nat.lt_or_ge f 2 with h | h
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h))
  · exact Or.inr (by omega)

theorem one_le_prime_pow (p f : ℕ) [Fact p.Prime] : 1 ≤ p ^ f :=
  Nat.one_le_pow _ _ (Fact.out : p.Prime).pos

theorem pn_pow {p s b : ℕ} (hp : p.Prime) (hs : s.Prime) (hps : p ≠ s) : ¬ p ∣ s ^ b := fun h =>
  hps ((Nat.prime_dvd_prime_iff_eq hp hs).1 (hp.dvd_of_dvd_pow h))

theorem pow_ne_two {r f : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : r ^ f ≠ 2 := by
  intro h
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp at h
  have : r ∣ 2 := h ▸ dvd_pow_self r hf.ne'
  exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp this)

theorem prime_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p = 3 ∨ p = 5 ∨ 7 ≤ p := by
  have h2 := hp.two_le
  by_contra h
  push Not at h
  obtain ⟨h3, h5, h7⟩ := h
  interval_cases p <;> norm_num at hp <;> omega

theorem prime_dvd_168 {q : ℕ} (hq : q.Prime) (h : q ∣ 168) : q = 2 ∨ q = 3 ∨ q = 7 := by
  have hle : q ≤ 168 := Nat.le_of_dvd (by norm_num) h
  interval_cases q <;> first | omega | exact absurd hq (by norm_num)

theorem prime_dvd_1920 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ 1920) : p = 3 ∨ p = 5 := by
  have e : (1920 : ℕ) = 2 ^ 7 * (3 * 5) := by norm_num
  rw [e] at h
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)) hp2
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h)

theorem prime_dvd_315 {p : ℕ} (hp : p.Prime) (h : p ∣ 315) : p = 3 ∨ p = 5 ∨ p = 7 := by
  have h' : p ∣ 3 * (3 * (5 * 7)) := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hp).mp h' with h3 | h'
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
  rcases (Nat.Prime.dvd_mul hp).mp h' with h3 | h'
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
  rcases (Nat.Prime.dvd_mul hp).mp h' with h5 | h7
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7))

theorem prime_dvd_HN {p : ℕ} (hp : p.Prime) (h : p ∣ 273030912000000) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 19 := by
  have h1 : p ∈ Nat.primeFactors 273030912000000 :=
    Nat.mem_primeFactors.2 ⟨hp, h, by norm_num⟩
  have hpf : Nat.primeFactors 273030912000000 = {2, 3, 5, 7, 11, 19} := by
    norm_num [Nat.primeFactors]
  rw [hpf] at h1
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h1

theorem prime_dvd_L34 {p : ℕ} (hp : p.Prime) (h : p ∣ 20160) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  rw [show (20160 : ℕ) = 2 ^ 6 * 3 ^ 2 * 5 * 7 by norm_num] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h7
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h5
    · rcases (Nat.Prime.dvd_mul hp).mp h with h2 | h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
          (hp.dvd_of_dvd_pow h3)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7)))

theorem prime_dvd_alt_seven {p : ℕ} (hp : p.Prime) (h : p ∣ 2520) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  rw [show (2520 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 * 7 by norm_num] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h7
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h5
    · rcases (Nat.Prime.dvd_mul hp).mp h with h2 | h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
          (hp.dvd_of_dvd_pow h3)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7)))

theorem prime_dvd_card_GL_six {q : ℕ} (hq : q.Prime) (h : q ∣ 20158709760) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 := by
  have hmem : q ∈ Nat.primeFactorsList 20158709760 :=
    (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hq, h⟩
  simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega

theorem prime_dvd_forty_eight {ℓ : ℕ} (hℓ : ℓ.Prime) (hd : ℓ ∣ 48) : ℓ = 2 ∨ ℓ = 3 := by
  rw [show (48 : ℕ) = 2 ^ 4 * 3 by norm_num] at hd
  rcases (Nat.Prime.dvd_mul hℓ).mp hd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp h)

theorem prime_dvd_onan {p : ℕ} (hp : p.Prime) (h : p ∣ 460815505920) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 19 ∨ p = 31 := by
  rw [show (460815505920 : ℕ) = 2 ^ 9 * 3 ^ 4 * 5 * 7 ^ 3 * 11 * 19 * 31 by norm_num] at h
  have hq : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq hpq =>
    (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h31
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h19
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h11
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h7
        · rcases (Nat.Prime.dvd_mul hp).mp h with h | h5
          · rcases (Nat.Prime.dvd_mul hp).mp h with h2 | h3
            · exact Or.inl (hq 2 Nat.prime_two (hp.dvd_of_dvd_pow h2))
            · exact Or.inr (Or.inl (hq 3 Nat.prime_three (hp.dvd_of_dvd_pow h3)))
          · exact Or.inr (Or.inr (Or.inl (hq 5 (by norm_num) h5)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hq 7 (by norm_num) (hp.dvd_of_dvd_pow h7)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hq 11 (by norm_num) h11)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hq 19 (by norm_num) h19))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hq 31 (by norm_num) h31))))))

theorem prime_dvd_seventy_two {q : ℕ} (hq : q.Prime) (h : q ∣ 72) : q = 2 ∨ q = 3 := by
  have h72 : (72 : ℕ) = 2 ^ 3 * 3 ^ 2 := by norm_num
  rw [h72] at h
  rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h1))

theorem prime_dvd_six {q : ℕ} (hq : q.Prime) (h : q ∣ 6) : q = 2 ∨ q = 3 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases q <;> simp_all <;> norm_num at hq

theorem prime_dvd_sixty {q : ℕ} (hq : q.Prime) (h : q ∣ 60) : q = 2 ∨ q = 3 ∨ q = 5 := by
  have hle : q ≤ 60 := Nat.le_of_dvd (by norm_num) h
  interval_cases q <;> first | omega | exact absurd hq (by norm_num)

theorem prime_dvd_tits {q : ℕ} (hq : q.Prime) (h : q ∣ 17971200) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 13 := by
  have hN : (17971200 : ℕ) = 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 := by norm_num
  rw [hN] at h
  rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).1 h1 with h4 | h4
    · rcases (Nat.Prime.dvd_mul hq).1 h4 with h6 | h6
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h6))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1
          (hq.dvd_of_dvd_pow h6)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).1
        (hq.dvd_of_dvd_pow h4))))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h1)))

theorem prime_dvd_twelve {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ 12) : ℓ = 2 ∨ ℓ = 3 := by
  have : ℓ ≤ 12 := Nat.le_of_dvd (by norm_num) h
  interval_cases ℓ <;> first | omega | (exfalso; revert hℓ; decide)

theorem prime_eq_two_three_or_five {r : ℕ} (hr : r.Prime) (h : r ∣ 720) : r = 2 ∨ r = 3 ∨ r = 5 := by
  have h' : r ∣ 2 ^ 4 * 3 ^ 2 * 5 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hr).1 h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1
        (hr.dvd_of_dvd_pow h2)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h1))

theorem prime_pow_27 {p f : ℕ} (hp : p.Prime) (hf : 0 < f) (h : p ^ f = 27) :
    p = 3 ∧ f = 3 := by
  have hp3 : p = 3 := by
    have hd : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 by
      rw [show (3 : ℕ) ^ 3 = 27 by norm_num, ← h]
      exact dvd_pow_self p hf.ne')
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
  subst hp3
  exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 3)
    (show 3 ^ f = 3 ^ 3 by norm_num [h])⟩

theorem prime_pow_eq_eight {p k : ℕ} (hp : p.Prime) (h : p ^ k = 8) : p = 2 ∧ k = 3 := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp at h
  have hp2 : p = 2 := by
    have h8 : p ∣ 2 ^ 3 := by
      rw [show (2 : ℕ) ^ 3 = 8 by norm_num, ← h]
      exact dvd_pow_self p hk
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h8)
  subst hp2
  exact ⟨rfl, Nat.pow_right_injective le_rfl (h.trans (by norm_num))⟩

theorem prime_pow_eq_eight_u38 {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (h : p ^ k = 8) :
    p = 2 ∧ k = 3 := by
  have h1 : p ∣ 2 ^ 3 := by
    rw [show (2 : ℕ) ^ 3 = 8 by norm_num, ← h]
    exact dvd_pow_self p (by omega)
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h1)
  subst hp2
  exact ⟨rfl, Nat.pow_right_injective (le_refl 2) (h.trans (by norm_num))⟩

theorem prime_pow_eq_five {p f : ℕ} (hp : p.Prime) (h : p ^ f = 5) : p = 5 ∧ f = 1 := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at h
  have hp5 : p = 5 := by
    have hdvd : p ∣ 5 := h ▸ dvd_pow_self p hf0
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd
  subst hp5
  have h' : 5 ^ f = 5 ^ 1 := by rw [h]; norm_num
  exact ⟨rfl, Nat.pow_right_injective (by norm_num) h'⟩

theorem prime_pow_eq_three {p e : ℕ} (hp : p.Prime) (he : 0 < e) (h : p ^ e = 3) :
    p = 3 ∧ e = 1 := by
  have hdvd : p ∣ 3 := h ▸ dvd_pow_self p he.ne'
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd
  subst hp3
  exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by simpa using h)⟩

theorem prime_pow_eq_two {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (h : p ^ f = 2) :
    p = 2 ∧ f = 1 := by
  have hp2 : p = 2 := by
    have hle : p ≤ p ^ f := Nat.le_self_pow (by omega) p
    have := hp.two_le
    omega
  subst hp2
  exact ⟨rfl, Nat.pow_right_injective le_rfl (h.trans (pow_one 2).symm)⟩

theorem primes_HS {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h : p ∣ 44352000) :
    p = 5 ∨ p = 7 ∨ p = 11 := by
  have h' : p ∣ 2 ^ 9 * 3 ^ 2 * 5 ^ 3 * 7 * 11 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul hp).mp h3 with h4 | h4
        · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h4); omega
        · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h4); omega
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h3))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1))

theorem primes_He {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h : p ∣ 4030387200) :
    p = 5 ∨ p = 7 ∨ p = 17 := by
  have h' : p ∣ 2 ^ 10 * 3 ^ 3 * 5 ^ 2 * 7 ^ 3 * 17 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul hp).mp h3 with h4 | h4
        · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h4); omega
        · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h4); omega
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h3))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
        (hp.dvd_of_dvd_pow h2)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1))

theorem primes_J2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h : p ∣ 604800) : p = 5 ∨ p = 7 := by
  have h' : p ∣ 2 ^ 7 * 3 ^ 3 * 5 ^ 2 * 7 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h2))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1)

theorem primes_M11 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h : p ∣ 7920) : p = 5 ∨ p = 11 := by
  have h' : p ∣ 2 ^ 4 * 3 ^ 2 * 5 * 11 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1)

theorem primes_M12 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h : p ∣ 95040) : p = 5 ∨ p = 11 := by
  have h' : p ∣ 2 ^ 6 * 3 ^ 3 * 5 * 11 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1)

theorem primes_M22 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h : p ∣ 443520) :
    p = 5 ∨ p = 7 ∨ p = 11 := by
  have h' : p ∣ 2 ^ 7 * 3 ^ 2 * 5 * 7 * 11 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul hp).mp h3 with h4 | h4
        · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h4); omega
        · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h4); omega
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3)
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1))

theorem primes_M23 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h : p ∣ 10200960) :
    p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 23 := by
  have h' : p ∣ 2 ^ 7 * 3 ^ 2 * 5 * 7 * 11 * 23 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul hp).mp h3 with h4 | h4
        · rcases (Nat.Prime.dvd_mul hp).mp h4 with h5 | h5
          · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h5); omega
          · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h5); omega
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h4)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1)))

theorem primes_M24 {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) (h : r ∣ 244823040) :
    r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 23 := by
  have h' : r ∣ 2 ^ 10 * 3 ^ 3 * 5 * 7 * 11 * 23 := by norm_num; exact h
  have hpp : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq hrq =>
    (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
  rcases (Nat.Prime.dvd_mul hr).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hr).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hr).mp h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul hr).mp h3 with h4 | h4
        · rcases (Nat.Prime.dvd_mul hr).mp h4 with h6 | h6
          · have := hpp 2 Nat.prime_two (hr.dvd_of_dvd_pow h6); omega
          · have := hpp 3 Nat.prime_three (hr.dvd_of_dvd_pow h6); omega
        · exact Or.inl (hpp 5 (by norm_num) h4)
      · exact Or.inr (Or.inl (hpp 7 (by norm_num) h3))
    · exact Or.inr (Or.inr (Or.inl (hpp 11 (by norm_num) h2)))
  · exact Or.inr (Or.inr (Or.inr (hpp 23 (by norm_num) h1)))

theorem primes_Ru {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h : p ∣ 145926144000) :
    p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 29 := by
  have h' : p ∣ 2 ^ 14 * 3 ^ 3 * 5 ^ 3 * 7 * 13 * 29 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul hp).mp h3 with h4 | h4
        · rcases (Nat.Prime.dvd_mul hp).mp h4 with h5 | h5
          · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h5); omega
          · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h5); omega
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h4))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1)))

theorem seven_le_of_ne_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h5 : p ≠ 5) : 7 ≤ p := by
  have h6 : p ≠ 6 := fun h => by
    rw [h] at hp
    norm_num at hp
  omega

theorem seven_le_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hp5 : p ≠ 5) : 7 ≤ p := by
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
  have h6 : p ≠ 6 := by rintro rfl; norm_num at hp
  omega

theorem seven_le_of_prime_ne {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3) (h5 : r ≠ 5) :
    7 ≤ r := by
  by_contra h
  interval_cases r <;> first | omega | exact absurd hr (by norm_num)

theorem t263_eq_one_of_pow_pow {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {g : G}
    {m k : ℕ} (hm : g ^ p ^ m = 1) (hk : g ^ 2 ^ k = 1) : g = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (Nat.Coprime.pow _ _ ((Nat.coprime_primes hp Nat.prime_two).mpr hp2))
    (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hk))

theorem three_le_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : 3 ≤ p := by
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlt : 2 < p := lt_of_le_of_ne h2 (Ne.symm hp2)
  omega

theorem three_le_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 3 ≤ p := by
  have := hp.two_le
  rcases Nat.lt_or_ge p 3 with h | h
  · exfalso
    exact hp2 (by omega)
  · exact h

theorem three_le_prime_pow {r f : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hf : 1 ≤ f) : 3 ≤ r ^ f :=
  le_trans (by have := hr.two_le; omega) (Nat.le_self_pow (by omega) r)

theorem three_lt_of_ne {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : 3 < p := by
  have := hp.two_le
  have h4 : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  omega

theorem triOdd_two_le_pow {ℓ f : ℕ} (hℓ : ℓ.Prime) (hf : 1 ≤ f) : 2 ≤ ℓ ^ f :=
  calc 2 ≤ ℓ := hℓ.two_le
    _ = ℓ ^ 1 := (pow_one ℓ).symm
    _ ≤ ℓ ^ f := Nat.pow_le_pow_right hℓ.pos hf

theorem uc22p22c_exists_prime_ge_five {n : ℕ} (hn : 3 ≤ n) :
    ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r ∣ 2 ^ n - 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = 8 * 2 ^ m :=
    ⟨n - 3, by rw [show n = 3 + (n - 3) by omega, pow_add]; norm_num⟩
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  by_contra hcon
  push Not at hcon
  have hpos : 2 ^ n - 1 ≠ 0 := by omega
  have hall : ∀ {d : ℕ}, d.Prime → d ∣ 2 ^ n - 1 → d = 3 := by
    intro d hd hdvd
    have hd5 : d < 5 := by
      by_contra h
      exact hcon d hd (by omega) hdvd
    have hodd : ¬ 2 ∣ 2 ^ n - 1 := by omega
    interval_cases d
    · exact absurd hd Nat.not_prime_zero
    · exact absurd hd Nat.not_prime_one
    · exact absurd hdvd hodd
    · rfl
    · exact absurd hd (by norm_num)
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hpos hall
  have hmod : ∀ k : ℕ, 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
    intro k
    induction k with
    | zero => left; rfl
    | succ k ih => rw [pow_succ]; omega
  have h := hmod (2 ^ n - 1).primeFactorsList.length
  rw [← hpow] at h
  omega

section

open Matrix
variable {p : ℕ}

theorem not_dvd_add_one_of_dvd_sub_one' {q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : 1 ≤ q)
    (h : p ∣ q - 1) : ¬ p ∣ q + 1 := by
  intro h'
  have h2 : p ∣ (q + 1) - (q - 1) := Nat.dvd_sub h' h
  have h3 : (q + 1) - (q - 1) = 2 := by omega
  rw [h3] at h2
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)

end

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem dvd_pow_sub_one_iff {x : ℕ} (hx : 1 ≤ x) : p ∣ x ^ p - 1 ↔ p ∣ x - 1 := by
  have h1 : ((x ^ p - 1 : ℕ) : ZMod p) = ((x - 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hx), Nat.cast_sub hx, Nat.cast_pow, ZMod.pow_card]
  rw [← ZMod.natCast_eq_zero_iff, h1, ZMod.natCast_eq_zero_iff]

end

section

universe u v

theorem chevQ_prime_dvd_25920 {r : ℕ} (hr : r.Prime) (h : r ∣ 25920) :
    r = 2 ∨ r = 3 ∨ r = 5 := by
  have h' : r ∣ 2 ^ 6 * 3 ^ 4 * 5 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hr).1 h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1
        (hr.dvd_of_dvd_pow h2)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h1))

theorem coprime_card_of_not_dvd_pow {r k n : ℕ} (hr : r.Prime) (hn : ¬ r ∣ n) :
    Nat.Coprime (r ^ k) n :=
  Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hr).mpr hn)

theorem coprime_pow_of_ne {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hne : r ≠ p) (k : ℕ) :
    Nat.Coprime r (p ^ k) :=
  Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hp).2 hne)

theorem coprime_sub_one_and_add_one {p x : ℕ} (hp : p.Prime) (hx : p ∣ x) (hx1 : 1 ≤ x) :
    Nat.Coprime p (x - 1) ∧ Nat.Coprime p (x + 1) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have hx' : p ∣ (x - 1) + 1 := by rwa [Nat.sub_add_cancel hx1]
    exact hp.not_dvd_one ((Nat.dvd_add_right h).mp hx')
  · rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_right hx).mp h)

theorem div_add_two_le_max_sub_three {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 3 ≤ d) (hpd : p ∣ d) (hnd : ¬ (d = 6 ∧ p = 3)) : d / p + 2 ≤ max (d - 3) 3 := by
  obtain ⟨k, rfl⟩ := hpd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [Nat.mul_div_cancel_left k hp.pos]
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> simp_all
  · rcases Nat.lt_or_ge p 4 with hp4 | hp4
    · have : p = 3 := by omega
      subst this
      have : k ≠ 2 := fun h => hnd ⟨by omega, rfl⟩
      omega
    · have : 4 * k ≤ p * k := Nat.mul_le_mul_right k hp4
      omega

theorem dvd_of_zpow_eq_one {M : Type*} [Group M] {p : ℕ} (hp : p.Prime) {a : M}
    (hap : a ^ p = 1) (hne : a ≠ 1) {i : ℤ} (hi : a ^ i = 1) : (p : ℤ) ∣ i := by
  have := Fact.mk hp
  rw [← orderOf_eq_prime hap hne]
  exact orderOf_dvd_iff_zpow_eq_one.2 hi

theorem dvd_sub_one_or_dvd_add_one {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (h : p ∣ m ^ 2 - 1) : p ∣ m - 1 ∨ p ∣ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hfac : (k + 1) ^ 2 - 1 = k * (k + 2) :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [hfac] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h2
  · left
    simpa using h1
  · right
    simpa [add_assoc] using h2

theorem dvd_two_pow_div_sub_one' {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h : p ∣ 2 ^ n - 1) :
    p ∣ 2 ^ (n / p) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hpn
  rw [Nat.mul_div_cancel_left k hp.pos]
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  rw [Nat.cast_sub Nat.one_le_two_pow] at h ⊢
  push_cast at h ⊢
  rw [mul_comm p k, pow_mul, ZMod.pow_card] at h
  exact h

theorem eq_three_of_dvd_twelve {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ 12) : p = 3 := by
  have h' : p ∣ 2 ^ 2 * 3 := by simpa using h
  rcases (Nat.Prime.dvd_mul hp).1 h' with h2 | h3
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2)) hp2
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h3

theorem exists_pow_eq_of_pow_eq_one_of_not_dvd {M : Type*} [Monoid M] {p N : ℕ} (hp : p.Prime)
    (hpN : ¬ p ∣ N)
    (hN : 1 < N) {c : M} (hc : c ^ N = 1) : ∃ b : M, b ^ p = c ∧ b ^ N = 1 := by
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN) hN
  have hdm := Nat.div_add_mod (p * m) N
  rw [hm] at hdm
  refine ⟨c ^ m, ?_, ?_⟩
  · rw [← pow_mul, mul_comm m p, ← hdm, pow_succ, pow_mul, hc, one_pow, one_mul]
  · rw [← pow_mul, mul_comm m N, pow_mul, hc, one_pow]

theorem exists_pow_pow_eq_self {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Monoid G] {g : G}
    (hg : g ^ p = 1) {m : ℕ} (hm : ¬ p ∣ m) : ∃ n : ℕ, (g ^ m) ^ n = g := by
  have hcop : Nat.Coprime m p :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hm)
  obtain ⟨n, -, hn⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.out.one_lt
  refine ⟨n, ?_⟩
  rw [← pow_mul, ← Nat.div_add_mod (m * n) p, hn, pow_add, pow_mul, hg, one_pow, one_mul,
    pow_one]

theorem false_of_two_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : 2 ∣ p) : False := by
  obtain h1 | h1 := Nat.Prime.eq_one_or_self_of_dvd (p := p) hp 2 h
  · norm_num at h1
  · exact hp2 h1.symm

theorem five_le_of_mod_three {q : ℕ} [hq : Fact q.Prime] (hq3 : q % 3 = 1) : 5 ≤ q := by
  have hp := hq.out
  have := hp.two_le
  by_contra h
  push Not at h
  interval_cases q <;> first | omega | norm_num at hp

theorem five_seven_or_eleven_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p = 5 ∨ p = 7 ∨ 11 ≤ p := by
  by_cases h : p < 11
  · interval_cases p
    · exact Or.inl rfl
    · exact absurd hp (by norm_num)
    · exact Or.inr (Or.inl rfl)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
  · omega

theorem fsp_not_dvd_one (p : ℕ) (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using h))

theorem fsp_not_dvd_three (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) : ¬ (p : ℤ) ∣ 3 := by
  intro h
  have h' : p ∣ 3 := Int.natCast_dvd_natCast.mp (by simpa using h)
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h' with h1 | h1
  · exact hp.ne_one h1
  · exact hp3 h1

theorem fsp_not_dvd_two (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := by
  intro h
  have h' : p ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using h)
  rcases (Nat.dvd_prime Nat.prime_two).mp h' with h1 | h1
  · exact hp.ne_one h1
  · exact hp2 h1

theorem ggNSPosPE_one_le_f {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ 2 ^ f + 1) : 1 ≤ f := by
  by_contra hf
  have hf0 : f = 0 := by omega
  have hp_dvd_two : p ∣ 2 := by simpa [hf0] using hdvd
  have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd_two
  exact hp2 hp_eq

theorem ggNbrLangS1LinAux_two_le_div {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (h3 : p = 3 ∨ p = 5) (hsplit : p ∣ 2 ^ n - 1) (hpn : p ∣ n) : 2 ≤ n / p := by
  have hnne : n ≠ p := by
    rintro hn'
    rcases h3 with h3 | h5
    · subst h3; subst hn'; norm_num at hsplit
    · subst h5; subst hn'; norm_num at hsplit
  obtain ⟨k, hk⟩ := hpn
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hk; omega)
  have hkne : k ≠ 1 := fun h => hnne (by rw [hk, h, mul_one])
  rw [Nat.le_div_iff_mul_le hp.pos]
  calc 2 * p = p * 2 := by ring
    _ ≤ p * k := Nat.mul_le_mul_left p (by omega)
    _ = n := hk.symm

theorem ggRCST_eq_one_of_pow {H : Type*} [Group H] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x : H}
    {k : ℕ} (h2 : x ^ 2 ^ k = 1) (hpx : x ^ p = 1) : x = 1 := by
  have hcop : Nat.Coprime (2 ^ k) p :=
    Nat.Coprime.pow_left k ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
  have h1 : orderOf x ∣ Nat.gcd (2 ^ k) p :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hpx)
  rw [hcop, Nat.dvd_one, orderOf_eq_one_iff] at h1
  exact h1

theorem gkL_mem_of_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {l : List ℕ}, (∀ q ∈ l, q.Prime) → p ∣ l.prod → p ∈ l
  | [], _, h => by simp at h; exact absurd h hp.ne_one
  | q :: l, hl, h => by
      rw [List.prod_cons] at h
      rw [List.mem_cons]
      rcases hp.dvd_mul.mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hl q (by simp))).mp h)
      · exact Or.inr (gkL_mem_of_dvd_list_prod hp (fun r hr => hl r (by simp [hr])) h)

theorem gl12kA_not_dvd_of_dvd_pow {m p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (h : m ∣ 30 ^ m) : ¬ p ∣ m := by
  intro hpm
  have h30 : p ∣ 30 := hp.dvd_of_dvd_pow (hpm.trans h)
  have hle : p ≤ 30 := Nat.le_of_dvd (by norm_num) h30
  interval_cases p <;> first | omega | norm_num at hp

theorem gnrlq_coprime_two_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (f : ℕ) : Nat.Coprime (2 ^ f) p :=
  Nat.Coprime.pow_left f ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))

theorem hkt_exists_prime_dvd_ne_of_not_prime_power {m p : ℕ}
    (hm0 : m ≠ 0) (hm_not : ∀ n, m ≠ p ^ n) :
    ∃ q, Nat.Prime q ∧ q ∣ m ∧ q ≠ p := by
  by_contra! h
  have h' : ∀ {d}, Nat.Prime d → d ∣ m → d = p := by
    intro d hprime hdvd
    exact h d hprime hdvd
  apply hm_not (Nat.primeFactorsList m).length
  exact Nat.eq_prime_pow_of_unique_prime_dvd hm0 h'

theorem kcLie_not_dvd_pow_add_one {p x c : ℕ} (hp : p.Prime) (hpx : p ∣ x) (hc : c ≠ 0) :
    ¬ p ∣ x ^ c + 1 := by
  intro h
  have h1 : p ∣ x ^ c := dvd_pow hpx hc
  exact hp.not_dvd_one ((Nat.dvd_add_right h1).mp h)

theorem l6ke_prime_eq_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ 6) : p = 3 := by
  have h6 : p ∣ 2 * 3 := h
  rcases (Nat.Prime.dvd_mul hp).mp h6 with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hp2
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h

theorem lt_of_primitive {p ℓ m : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hprim : ∀ k : ℕ, 0 < k → k < m → ¬ ℓ ∣ p ^ k - 1) : m < ℓ := by
  by_contra hle
  push Not at hle
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have ha : (p : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hp).1 h)
  apply hprim (ℓ - 1) (by have := hℓ.two_le; omega) (by have := hℓ.two_le; omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow,
    ZMod.pow_card_sub_one_eq_one ha, Nat.cast_one, sub_self]

theorem lt_pow_two_of_prime {p : ℕ} (hp : p.Prime) : p < p ^ 2 := by
  nlinarith [hp.two_le]

theorem ltrca_two_pow_le_of_dvd {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpq : p ∣ 2 ^ n + 1) : 2 ≤ 2 ^ n := by
  have h1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      rw [h] at hpq
      norm_num at hpq
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpq)
    · exact h
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h1

theorem ne_of_primitive {p ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : 0 < m) (hd : ℓ ∣ p ^ m - 1) :
    ℓ ≠ p := by
  rintro rfl
  have h1 : ℓ ∣ ℓ ^ m := dvd_pow_self ℓ (by omega)
  have h2 := Nat.dvd_sub h1 hd
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hℓ.pos)] at h2
  exact hℓ.one_lt.ne' (Nat.dvd_one.mp h2)

theorem not_dvd_6048 {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hr7 : r ≠ 7) :
    ¬ r ∣ 6048 := by
  intro h
  have h' : r ∣ 2 ^ 5 * 3 ^ 3 * 7 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hr).1 h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | h2
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h2))
    · exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (hr.dvd_of_dvd_pow h2))
  · exact hr7 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h1)

theorem not_dvd_div_small {p e : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {D : List ℕ}
    (h : ∀ d ∈ D, e ∣ d → d / e ∣ 120 ∧ d / e ≤ 10) : ∀ d ∈ D, e ∣ d → ¬ p ∣ d / e := by
  intro d hd hed hpd
  obtain ⟨h120, h10⟩ := h d hd hed
  have hle : p ≤ 10 := (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos h120 (by norm_num)) hpd).trans h10
  have h' : p ∣ 120 := hpd.trans h120
  interval_cases p <;> first | omega | (norm_num at hp)

lemma not_dvd_of_card_dvd_two {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hx : x ∣ 2) :
    ¬ p ∣ x :=
  fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (h.trans hx))

theorem not_dvd_of_dvd_two_mul_three {m a b p : ℕ} (hm : m ∣ 2 ^ a * 3 ^ b) (hp : p.Prime)
    (hp5 : 5 ≤ p) : ¬ p ∣ m := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).1 (h.trans hm) with h2 | h3
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h3)
    omega

theorem not_dvd_pow {p ℓ n : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hne : ℓ ≠ p) :
    ¬ p ∣ ℓ ^ n := fun h =>
  hne ((Nat.prime_dvd_prime_iff_eq hp hℓ).1 (hp.dvd_of_dvd_pow h)).symm

theorem not_dvd_small_of_three_lt {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hk0 : 0 < k) (hk : k ≤ 6) (hk5 : k ≠ 5) : ¬ p ∣ k := by
  intro h
  have hle : p ≤ k := Nat.le_of_dvd hk0 h
  have hp4 : 4 ≤ p := by omega
  have hp6 : p ≤ 6 := by omega
  interval_cases p
  · exact absurd hp (by norm_num)
  · have hk6 : k = 6 := by omega
    subst k
    norm_num at h
  · exact absurd hp (by norm_num)

theorem not_dvd_smooth {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (a b c d : ℕ) :
    ¬ p ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  have key : ∀ {q k : ℕ}, 0 < q → q ≤ 7 → p ∣ q ^ k → False := fun hq hq7 h =>
    absurd (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h)) (by omega)
  intro h
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · exact key (by norm_num) (by norm_num) h
      · exact key (by norm_num) (by norm_num) h
    · exact key (by norm_num) (by norm_num) h
  · exact key (by norm_num) (by norm_num) h

theorem not_five_dvd_pow {ℓ f : ℕ} (hℓ : ℓ.Prime) (hℓ5 : ℓ ≠ 5) : ¬ 5 ∣ ℓ ^ f := fun h =>
  hℓ5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hℓ).1 (Nat.prime_five.dvd_of_dvd_pow h)).symm

theorem not_prime_of_two_dvd {n : ℕ} (h2 : 2 ∣ n) (hne : n ≠ 2) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_two_or_odd' with h | ho
  · exact hne h
  · exact ho.not_two_dvd_nat h2

theorem pow_mod_three_ne_zero {r f : ℕ} (hr : r.Prime) (hr3 : r ≠ 3) : r ^ f % 3 ≠ 0 := by
  intro h
  have h3 : 3 ∣ r := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
  exact hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h3).symm

theorem prime_cases_B {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ 11 ≤ p := by
  rcases Nat.lt_or_ge 10 p with h | h
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · have := hp.two_le
    interval_cases p <;> first | omega | exact absurd hp (by norm_num)

theorem prime_dvd_6048 {p : ℕ} (hp : p.Prime) (h : p ∣ 6048) : p = 2 ∨ p = 3 ∨ p = 7 := by
  rw [show (6048 : ℕ) = 2 ^ 5 * 3 ^ 3 * 7 by norm_num] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h7
  · rcases (Nat.Prime.dvd_mul hp).mp h with h2 | h3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        (hp.dvd_of_dvd_pow h3)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7))

theorem prime_dvd_alt_nine {p : ℕ} (hp : p.Prime) (h : p ∣ 181440) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have h237 : p ∣ 2 ^ 6 ∨ p ∣ 3 ^ 4 ∨ p ∣ 5 ∨ p ∣ 7 := by
    have hf : 181440 = 2 ^ 6 * 3 ^ 4 * 5 * 7 := by norm_num
    rw [hf] at h
    rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hpq {q : ℕ} (hq : q.Prime) (h : p ∣ q) : p = q := by
    rcases (Nat.dvd_prime hq).mp h with h1 | h1
    · exact absurd h1 hp.ne_one
    · exact h1
  rcases h237 with h | h | h | h
  · exact Or.inl (hpq (by norm_num) (hp.dvd_of_dvd_pow h))
  · exact Or.inr (Or.inl (hpq (by norm_num) (hp.dvd_of_dvd_pow h)))
  · exact Or.inr (Or.inr (Or.inl (hpq (by norm_num) h)))
  · exact Or.inr (Or.inr (Or.inr (hpq (by norm_num) h)))

theorem prime_dvd_and_two_pow_le {p e M : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (h : p * (p ^ 2 - 1) = 2 ^ (e + 1) * M) : p ∣ M ∧ 2 ^ e ≤ p + 1 := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hcop : Nat.Coprime p (2 ^ (e + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  refine ⟨?_, ?_⟩
  · have h1 : p ∣ 2 ^ (e + 1) * M := h ▸ dvd_mul_right p _
    exact hcop.dvd_of_dvd_mul_left h1
  · have h2 : 2 ^ (e + 1) ∣ p * (p ^ 2 - 1) := ⟨M, h⟩
    have h3 : 2 ^ (e + 1) ∣ p ^ 2 - 1 := hcop.symm.dvd_of_dvd_mul_left h2
    obtain ⟨u, hu⟩ := hpodd
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    have h4 : p ^ 2 - 1 = 4 * (u * (u + 1)) := by
      have : p ^ 2 = 4 * (u * (u + 1)) + 1 := by rw [hu]; ring
      omega
    have h5 : 2 ^ (f + 1 + 1) = 4 * 2 ^ f := by ring
    rw [h4, h5] at h3
    have h6 : 2 ^ f ∣ u * (u + 1) := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h3
    have key : 2 ^ f ∣ u ∨ 2 ^ f ∣ u + 1 := by
      by_cases hu2 : 2 ∣ u
      · left
        have hc : Nat.Coprime (2 ^ f) (u + 1) :=
          Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ⟨u / 2, by omega⟩)
        exact hc.dvd_of_dvd_mul_right h6
      · right
        have hc : Nat.Coprime (2 ^ f) u :=
          Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ⟨u / 2, by omega⟩)
        exact hc.dvd_of_dvd_mul_left h6
    have h7 : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
    rcases key with hk | hk
    · have := Nat.le_of_dvd (by omega) hk
      omega
    · have := Nat.le_of_dvd (by omega) hk
      omega

theorem prime_dvd_threesixty {r : ℕ} (hr : r.Prime) (h : r ∣ 360) :
    r = 2 ∨ r = 3 ∨ r = 5 := by
  have h' : r ∣ 2 ^ 3 * 3 ^ 2 * 5 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hr).1 h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1
        (hr.dvd_of_dvd_pow h2)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h1))

theorem prime_dvd_two_three_five {r a b c : ℕ} (hr : r.Prime) (h : r ∣ 2 ^ a * 3 ^ b * 5 ^ c) :
    r = 2 ∨ r = 3 ∨ r = 5 := by
  rcases (Nat.Prime.dvd_mul hr).mp h with h1 | h5
  · rcases (Nat.Prime.dvd_mul hr).mp h1 with h2 | h3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp
        (hr.dvd_of_dvd_pow h3)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp
      (hr.dvd_of_dvd_pow h5)))

theorem prime_power_successor_trichotomy
    {p q a b : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (ha : 0 < a) (hb : 0 < b) (heq : p ^ a = q ^ b + 1) :
    (p = 2 ∧ b = 1 ∧ Nat.Prime a ∧ q = 2 ^ a - 1) ∨
      (q = 2 ∧ a = 1 ∧ ∃ m : ℕ, b = 2 ^ m ∧ p = 2 ^ (2 ^ m) + 1) ∨
        (p ^ a = 9 ∧ q ^ b = 8) := by
  have odd_dvd_two_pow_eq_one : ∀ {d n : ℕ}, Odd d → d ∣ 2 ^ n → d = 1 := by
    intro d n hd hdiv
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
    cases k with
    | zero => simp
    | succ k =>
        exact False.elim (hd.not_two_dvd_nat (dvd_pow_self 2 (Nat.succ_ne_zero k)))
  have odd_geom_sum_of_odd :
      ∀ {x n : ℕ}, Odd x → Odd n → Odd (∑ i ∈ Finset.range n, x ^ i) := by
    intro x n hx hn
    rw [Finset.odd_sum_iff_odd_card_odd]
    simpa [hx.pow] using hn
  by_cases ha1 : a = 1
  · subst a
    simp only [pow_one] at heq
    right
    left
    have hq2 : q = 2 := by
      rcases hq.eq_two_or_odd' with hq2 | hqodd
      · exact hq2
      · have hpEven : Even p := by
          rw [heq]
          exact hqodd.pow.add_one
        rcases hp.eq_two_or_odd' with hp2 | hpodd
        · subst p
          have hqle : q ≤ q ^ b := Nat.le_pow hb
          have hqge : 2 ≤ q := hq.two_le
          omega
        · rcases hpEven with ⟨u, hu⟩
          rcases hpodd with ⟨v, hv⟩
          omega
    subst q
    obtain ⟨n, hn⟩ :=
      Nat.pow_of_pow_add_prime (a := 2) (n := b) (by norm_num) hb.ne'
        (by simpa [heq] using hp)
    exact ⟨rfl, rfl, n, hn, by simpa [hn] using heq⟩
  by_cases hb1 : b = 1
  · subst b
    simp only [pow_one] at heq
    have hq' : Nat.Prime (p ^ a - 1) := by
      convert hq using 1
      omega
    obtain ⟨hp2, haPrime⟩ := Nat.prime_of_pow_sub_one_prime ha1 hq'
    left
    subst p
    exact ⟨rfl, rfl, haPrime, by omega⟩
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  have hp2_or_hq2 : p = 2 ∨ q = 2 := by
    rcases hp.eq_two_or_odd' with hp2 | hpodd
    · exact Or.inl hp2
    rcases hq.eq_two_or_odd' with hq2 | hqodd
    · exact Or.inr hq2
    exfalso
    have hpowa : Odd (p ^ a) := hpodd.pow
    have hqpowb : Odd (q ^ b) := hqodd.pow
    rcases hpowa with ⟨u, hu⟩
    rcases hqpowb with ⟨v, hv⟩
    omega
  right
  right
  rcases hp2_or_hq2 with hp2 | hq2
  · subst p
    have hqodd : Odd q := (hq.eq_two_or_odd').resolve_left (by
      intro hq2
      subst q
      have hleft : Even (2 ^ a) := Nat.even_pow.mpr ⟨even_two, by omega⟩
      have hright : Even (2 ^ b) := Nat.even_pow.mpr ⟨even_two, by omega⟩
      rcases hleft with ⟨u, hu⟩
      rcases hright with ⟨v, hv⟩
      omega)
    have hfour : 4 ∣ 2 ^ a := by
      simpa using Nat.pow_dvd_pow 2 ha2
    have hbOdd : Odd b := by
      rcases Nat.even_or_odd b with hbEven | hbOdd
      · exfalso
        rcases hbEven with ⟨c, hc⟩
        have hsq : q ^ b = (q ^ c) ^ 2 := by
          simp [hc, pow_two, pow_add]
        have hxodd : Odd (q ^ c) := hqodd.pow
        have height : 8 ∣ (q ^ c) ^ 2 - 1 :=
          Nat.eight_dvd_sq_sub_one_of_odd hxodd
        rcases hfour with ⟨u, hu⟩
        rcases height with ⟨v, hv⟩
        omega
      · exact hbOdd
    have hqnot : ¬(2 : ℤ) ∣ (q : ℤ) := by
      exact_mod_cast hqodd.not_two_dvd_nat
    have hbnot : ¬(2 : ℤ) ∣ (b : ℤ) := by
      exact_mod_cast hbOdd.not_two_dvd_nat
    have hqplus : (2 : ℤ) ∣ (q : ℤ) - (-1) := by
      rcases hqodd with ⟨c, hc⟩
      use c + 1
      omega
    have hmult :=
      emultiplicity_pow_sub_pow_of_prime Int.prime_two hqplus hqnot hbnot
    have hcast : (q : ℤ) ^ b + 1 = (2 : ℤ) ^ a := by
      exact_mod_cast heq.symm
    rw [Odd.neg_one_pow hbOdd, sub_neg_eq_add, hcast,
      emultiplicity_pow_self (by norm_num : (2 : ℤ) ≠ 0)
        (by norm_num [Int.isUnit_iff] : ¬IsUnit (2 : ℤ))] at hmult
    have hdivZ : (2 : ℤ) ^ a ∣ (q : ℤ) + 1 :=
      (emultiplicity_eq_coe.mp hmult.symm).1
    have hdiv : 2 ^ a ∣ q + 1 := by
      exact_mod_cast hdivZ
    have hle : q + 1 ≤ 2 ^ a := by
      rw [heq]
      exact Nat.add_le_add_right (Nat.le_pow hb) 1
    have heqq : q + 1 = 2 ^ a :=
      Nat.le_antisymm hle (Nat.le_of_dvd (by omega) hdiv)
    have hpow : q ^ b = q := by omega
    exact False.elim (hb1 ((Nat.pow_eq_self_iff hq.one_lt).mp hpow))
  · subst q
    have hpodd : Odd p := (hp.eq_two_or_odd').resolve_left (by
      intro hp2
      subst p
      have hleft : Even (2 ^ a) := Nat.even_pow.mpr ⟨even_two, by omega⟩
      have hright : Even (2 ^ b) := Nat.even_pow.mpr ⟨even_two, by omega⟩
      rcases hleft with ⟨u, hu⟩
      rcases hright with ⟨v, hv⟩
      omega)
    have hsub : p ^ a - 1 = 2 ^ b := by
      exact (Nat.sub_eq_iff_eq_add (Nat.one_le_pow a p hp.pos)).2 (by simpa [add_comm] using heq)
    have haEven : Even a := by
      rcases Nat.even_or_odd a with haEven | haOdd
      · exact haEven
      · exfalso
        let S := ∑ i ∈ Finset.range a, p ^ i
        have hSodd : Odd S := odd_geom_sum_of_odd hpodd haOdd
        have hfac : S * (p - 1) = p ^ a - 1 := by
          simpa [S] using geom_sum_mul_of_one_le hp.one_le a
        have hSdvd : S ∣ 2 ^ b := by
          refine ⟨p - 1, ?_⟩
          exact (hfac.trans hsub).symm
        have hS1 : S = 1 := odd_dvd_two_pow_eq_one hSodd hSdvd
        have hpow : p ^ a = p := by
          rw [hS1, one_mul] at hfac
          exact Nat.sub_one_cancel (Nat.pow_pos hp.pos) hp.pos hfac.symm
        exact ha1 ((Nat.pow_eq_self_iff hp.one_lt).mp hpow)
    rcases haEven with ⟨c, hc⟩
    have hcpos : 0 < c := by omega
    let x := p ^ c
    have hxodd : Odd x := hpodd.pow
    have hxpos : 0 < x := Nat.pow_pos hp.pos
    have hfac : (x - 1) * (x + 1) = 2 ^ b := by
      calc
        (x - 1) * (x + 1) = x ^ 2 - 1 := by
          obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ x)
          rw [hy]
          simp only [Nat.add_sub_cancel_left]
          rw [mul_add]
          trans y * (1 + y) + (y + 1) * 1 - 1
          · simp
          · ring_nf
        _ = p ^ a - 1 := by simp [x, hc, pow_two, pow_add]
        _ = 2 ^ b := hsub
    have hleftDvd : x - 1 ∣ 2 ^ b := ⟨x + 1, hfac.symm⟩
    have hrightDvd : x + 1 ∣ 2 ^ b := ⟨x - 1, by simpa [mul_comm] using hfac.symm⟩
    obtain ⟨r, hrb, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hleftDvd
    obtain ⟨s, hsb, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hrightDvd
    have hr0 : r ≠ 0 := by
      intro hrzero
      rw [hrzero, pow_zero] at hr
      rcases hxodd with ⟨u, hu⟩
      omega
    have hrs : r ≤ s := by
      apply (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
      rw [← hr, ← hs]
      omega
    have hpowDvd : 2 ^ r ∣ 2 ^ s := Nat.pow_dvd_pow 2 hrs
    have htwoDvd : 2 ^ r ∣ 2 := by
      have h1 : 2 ^ r ∣ x + 1 := by simpa [hs] using hpowDvd
      have h2 : 2 ^ r ∣ x - 1 := by simp [hr]
      convert Nat.dvd_sub h1 h2 using 1
      omega
    have hrpow : 2 ^ r = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp htwoDvd with h | h
      · have : r = 0 := by simpa using (Nat.pow_eq_one.mp h)
        exact False.elim (hr0 this)
      · exact h
    have hx : x = 3 := by omega
    have hpa : p ^ a = 9 := by
      calc
        p ^ a = (p ^ c) ^ 2 := by simp [hc, pow_two, pow_add]
        _ = x ^ 2 := by rfl
        _ = 9 := by simp [hx]
    exact ⟨hpa, by omega⟩

theorem psl28_prime_dvd_504_ne_two {r : ℕ}
    (hr : Nat.Prime r) (hr_dvd : r ∣ 504) (hr_ne_two : r ≠ 2) :
    r = 3 ∨ r = 7 := by
  have hfac : 504 = 8 * 9 * 7 := by norm_num
  rw [hfac] at hr_dvd
  rcases (Nat.Prime.dvd_mul hr).mp hr_dvd with h89 | h7
  · rcases (Nat.Prime.dvd_mul hr).mp h89 with h8 | h9
    · have h2 : r = 2 := by
        have h8' : r ∣ 2 ^ 3 := by simpa using h8
        exact Nat.prime_eq_prime_of_dvd_pow hr Nat.prime_two h8'
      exact (hr_ne_two h2).elim
    · have h3 : r = 3 := by
        have h9' : r ∣ 3 ^ 2 := by simpa using h9
        exact Nat.prime_eq_prime_of_dvd_pow hr Nat.prime_three h9'
      exact Or.inl h3
  · have h7eq : r = 7 := by
      have h7' : r ∣ 7 ^ 1 := by simpa using h7
      exact Nat.prime_eq_prime_of_dvd_pow hr (by decide) h7'
    exact Or.inr h7eq

theorem pzm_not_dvd_succ {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h3 : p ∣ r + 3) :
    ¬ p ∣ r + 1 := by
  intro h1
  have h := Nat.dvd_sub h3 h1
  have hsub : r + 3 - (r + 1) = 2 := by omega
  rw [hsub] at h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)

theorem rc_not_both {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ (p ∣ 2 ^ n - 1 ∧ p ∣ 2 ^ n + 1) := by
  rintro ⟨h1, h2⟩
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hsub : 2 ^ n + 1 - (2 ^ n - 1) = 2 := by omega
  have hd : p ∣ 2 := by
    rw [← hsub]
    exact Nat.dvd_sub h2 h1
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

theorem rk2_coprime_six {f : ℕ} (hf : f.Prime) (hf5 : 5 ≤ f) : Nat.Coprime f 6 := by
  rw [Nat.Prime.coprime_iff_not_dvd hf]
  intro hd
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases f
  · norm_num at hd
  · exact absurd hf (by norm_num)

theorem s168e3_not_dvd_336 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq7 : q ≠ 7) :
    ¬ q ∣ 336 := by
  intro h
  have h336 : 336 = 2 ^ 4 * (3 * 7) := by norm_num
  rw [h336] at h
  rcases hq.dvd_mul.mp h with h2 | h37
  · have hq2dvd : q ∣ 2 := hq.dvd_of_dvd_pow h2
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2dvd)
  · rcases hq.dvd_mul.mp h37 with h3 | h7
    · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)
    · exact hq7 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_seven).mp h7)

theorem s16e_not_cube_dvd_gl8 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ p ^ 3 ∣ 5348063769211699200 := by
  intro h
  have hdvd : p ∣ 5348063769211699200 := (dvd_pow_self p (by norm_num)).trans h
  have hfac : (5348063769211699200 : ℕ) = 2 ^ 28 * 3 ^ 5 * 5 ^ 2 * 7 ^ 2 * 17 * 31 * 127 := by
    norm_num
  rw [hfac] at hdvd
  rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul hp).1 h3 with h4 | h4
        · rcases (Nat.Prime.dvd_mul hp).1 h4 with h5 | h5
          · rcases (Nat.Prime.dvd_mul hp).1 h5 with h6 | h6
            · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
                (hp.dvd_of_dvd_pow h6))
            · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
                (hp.dvd_of_dvd_pow h6))
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).1
              (hp.dvd_of_dvd_pow h5)
            subst this
            norm_num at h
        · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).1
            (hp.dvd_of_dvd_pow h4)
          subst this
          norm_num at h
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)).1 h3
        subst this
        norm_num at h
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31)).1 h2
      subst this
      norm_num at h
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 127)).1 h1
    subst this
    norm_num at h

theorem s16e_sig_coprime_six {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) :
    Nat.Coprime r 6 := by
  have h2 : Nat.Coprime r 2 := (Nat.coprime_primes hr Nat.prime_two).mpr hr2
  have h3 : Nat.Coprime r 3 := (Nat.coprime_primes hr Nat.prime_three).mpr hr3
  exact Nat.Coprime.mul_right h2 h3

lemma s16h_prime_dvd_168 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h : q ∣ 168) :
    q = 3 ∨ q = 7 := by
  have h168 : (168 : ℕ) = 2 ^ 3 * 3 * 7 := by norm_num
  rw [h168] at h
  rcases hq.dvd_mul.mp h with h1 | h7
  · rcases hq.dvd_mul.mp h1 with h2 | h3
    · have h2' : q ∣ 2 := hq.dvd_of_dvd_pow h2
      have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2'
      exact absurd this hq2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp h3)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp h7)

theorem s7crk_prime_dvd {p : ℕ} (hp : p.Prime) (h : p ∣ 241920) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have h' : p ∣ 2 ^ 8 * 3 ^ 3 * 5 * 7 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h3))
      · exact Or.inr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1)))

theorem seven_le_of_prime_of_five_lt {p : ℕ} (hpprime : p.Prime) (hp5 : 5 < p) : 7 ≤ p := by
  by_contra h
  have hp6 : p ≤ 6 := by omega
  interval_cases p; norm_num at hpprime

theorem small_not_sq_120 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ^ 2 ∣ 120) : False := by
  have hle : p ≤ 11 := by
    have : p ^ 2 ≤ 120 := Nat.le_of_dvd (by norm_num) h
    nlinarith [hp.two_le]
  interval_cases p <;>
    first | omega | (norm_num at hp)

theorem small_not_sq_336 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : p ^ 2 ∣ 336) :
    False := by
  have hle : p ≤ 18 := by
    have : p ^ 2 ≤ 336 := Nat.le_of_dvd (by norm_num) h
    nlinarith [hp.two_le]
  interval_cases p <;>
    first | omega | (norm_num at hp)

theorem succ_le_two_pow_of_dvd_sub {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hba : b < a) (h : p ∣ 2 ^ a - 2 ^ b) : p + 1 ≤ 2 ^ a := by
  have hsplit : 2 ^ a - 2 ^ b = 2 ^ b * (2 ^ (a - b) - 1) := by
    have hab : a = b + (a - b) := (Nat.add_sub_cancel' (le_of_lt hba)).symm
    have h2a : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add, ← hab]
    rw [h2a, Nat.mul_sub_left_distrib, mul_one]
  have hcop : Nat.Coprime p (2 ^ b) :=
    ((Nat.coprime_primes hp Nat.prime_two).2 hp2).pow_right b
  have hdiv : p ∣ 2 ^ (a - b) - 1 := by
    rw [hsplit] at h
    exact hcop.dvd_of_dvd_mul_left h
  have hpos : 0 < 2 ^ (a - b) - 1 := by
    have h1 : 1 ≤ a - b := Nat.sub_pos_of_lt hba
    have h2 : 2 ≤ 2 ^ (a - b) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (a - b) := Nat.pow_le_pow_right (by norm_num) h1
    omega
  have hple : p ≤ 2 ^ (a - b) - 1 := Nat.le_of_dvd hpos hdiv
  have hsub : 2 ^ (a - b) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le a b)
  omega

theorem tfim_five_le_of_prime_ne_two_ne_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) : 5 ≤ p := by
  have hodd : Odd p := ((Fact.out : Nat.Prime p).eq_two_or_odd').resolve_left hp2
  obtain ⟨k, hk⟩ := hodd
  have h2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  omega

theorem theorem_13_6_two_mul_u_le_card_P_sub_one_of_pf13_2
    {p q u cardP : ℕ}
    (hp : Nat.Prime p)
    (hp_ne_two : p ≠ 2)
    (hPcard : cardP = p ^ q)
    (hu : u ≤ (p ^ q - 1) / (p - 1)) :
    2 * u ≤ cardP - 1 := by
  have hp_ge3 : 3 ≤ p := by
    have hp2le : 2 ≤ p := hp.two_le
    omega
  have hden_ge : 2 ≤ p - 1 := by omega
  have hquot_le : (p ^ q - 1) / (p - 1) ≤ (p ^ q - 1) / 2 := by
    exact Nat.div_le_div (Nat.le_refl (p ^ q - 1)) hden_ge
      (by decide : (2 : ℕ) ≠ 0)
  have hu_half : u ≤ (p ^ q - 1) / 2 := hu.trans hquot_le
  have hmul : u * 2 ≤ p ^ q - 1 := by
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hu_half
  omega

theorem two_le_of_dvd_two_pow_sub_one {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hpq : p ∣ 2 ^ n - 1) :
    2 ≤ n := by
  by_contra h
  have hn1 : n = 1 := by omega
  subst hn1
  exact hp.not_dvd_one (by simpa using hpq)

theorem uc22s2112r34q35_prime_not_dvd_480 {s : ℕ} (hs : s.Prime) (hs7 : 7 ≤ s) :
    ¬ s ∣ 480 := by
  intro hd
  have hfac : 480 = 2 ^ 5 * 3 * 5 := by norm_num
  rw [hfac] at hd
  rcases (Nat.Prime.dvd_mul hs).mp hd with h | h5
  · rcases (Nat.Prime.dvd_mul hs).mp h with h2 | h3
    · have : s = 2 :=
        (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow h2)
      omega
    · have : s = 3 := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp h3
      omega
  · have : s = 5 :=
      (Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5)).mp h5
    omega

theorem uc22s2112r34q35_prime_not_dvd_5760 {s : ℕ} (hs : s.Prime) (hs7 : 7 ≤ s) :
    ¬ s ∣ 5760 := by
  intro hd
  have hfac : 5760 = 2 ^ 7 * 3 ^ 2 * 5 := by norm_num
  rw [hfac] at hd
  rcases (Nat.Prime.dvd_mul hs).mp hd with h | h5
  · rcases (Nat.Prime.dvd_mul hs).mp h with h2 | h3
    · have : s = 2 :=
        (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow h2)
      omega
    · have : s = 3 :=
        (Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp (hs.dvd_of_dvd_pow h3)
      omega
  · have : s = 5 :=
      (Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5)).mp h5
    omega

theorem w183_sq_not_dvd_six {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ^ 2 ∣ 6 := by
  intro h
  have hle : p ^ 2 ≤ 6 := Nat.le_of_dvd (by norm_num) h
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  have h3 : 3 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
  norm_num at h3
  omega

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem dvd_pow_add_one_iff {x : ℕ} : p ∣ x ^ p + 1 ↔ p ∣ x + 1 := by
  have h1 : ((x ^ p + 1 : ℕ) : ZMod p) = ((x + 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow, ZMod.pow_card]
  rw [← ZMod.natCast_eq_zero_iff, h1, ZMod.natCast_eq_zero_iff]

end

end

end CFSG
