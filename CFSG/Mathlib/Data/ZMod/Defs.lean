module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring.RingNF
public import Init.BinderNameHint
public import Init.Core
public import Init.Data.Bool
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
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Computability.Reduce
public import Mathlib.GroupTheory.Nilpotent
import CFSG.Shared.Mathlib.Data.ZMod.Basic_2

/-!
# Supplementary lemmas for `Mathlib.Data.ZMod.Defs`

Lemmas about notions from `Mathlib.Data.ZMod.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem cast_eq_one_of_dvd_sub_one {p q : ℕ} (hq : 1 ≤ q) (hpq : p ∣ q - 1) :
    (q : ZMod p) = 1 := by
  have h := (ZMod.natCast_eq_zero_iff (q - 1) p).mpr hpq
  rw [Nat.cast_sub hq, Nat.cast_one, sub_eq_zero] at h
  exact h

theorem eq_of_two_mul_eq_zero {k : ℕ} [NeZero k] {a b : ZMod k} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha2 : 2 * a = 0) (hb2 : 2 * b = 0) : a = b := by
  have key : ∀ c : ZMod k, c ≠ 0 → 2 * c = 0 → 2 * c.val = k := by
    intro c hc0 hc2
    have h1 : ((2 * c.val : ℕ) : ZMod k) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hc2
    have h2 := (ZMod.natCast_eq_zero_iff (2 * c.val) k).mp h1
    have hpos : 0 < c.val := by
      rcases Nat.eq_zero_or_pos c.val with h | h
      · exact absurd ((ZMod.val_eq_zero c).mp h) hc0
      · exact h
    have hlt : c.val < k := ZMod.val_lt c
    obtain ⟨m, hm⟩ := h2
    have hm1 : m = 1 := by
      rcases m with _ | _ | m
      · omega
      · rfl
      · nlinarith
    rw [hm1, mul_one] at hm
    exact hm
  apply ZMod.val_injective
  have := key a ha ha2
  have := key b hb hb2
  omega

theorem five_eq_zero : (5 : ZMod 5) = 0 := rfl

theorem four_mul_two_pow (k : ℕ) : (4 : ZMod (2 ^ (k + 2))) * 2 ^ k = 0 := by
  have h : ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 2))) = 0 := ZMod.natCast_self _
  have h' : (2 : ZMod (2 ^ (k + 2))) ^ (k + 2) = 0 := by exact_mod_cast h
  calc (4 : ZMod (2 ^ (k + 2))) * 2 ^ k = 2 ^ (k + 2) := by ring
    _ = 0 := h'

theorem ggTor_pow_m {m : ℕ} (ζ : Multiplicative (ZMod m)) : ζ ^ m = 1 := by
  rw [← ofAdd_toAdd ζ, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

theorem half_modulus_add_self (h : ℕ) :
    (h : ZMod (2 * h)) + h = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

theorem k7_cast_eq_zero {x : ℕ} (hx : x < 5) : ((x : ℕ) : ZMod 5) = 0 ↔ x = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    exact Nat.eq_zero_of_dvd_of_lt h hx
  · rintro rfl
    exact dvd_zero 5

theorem lane_cast_inj {N a b : ℕ} (ha : a < N) (hb : b < N) :
    ((a : ZMod N) = (b : ZMod N)) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem n_add_n {n : ℕ} : ((n : ZMod (2 * n)) + n) = 0 := by
  have h : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self _
  push_cast at h
  linear_combination h

theorem natCast_ne_zero_two_mul (N : ℕ) [NeZero N] : ((N : ℕ) : ZMod (2 * N)) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff N (2 * N)).1 h
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have := Nat.le_of_dvd hpos this
  omega

theorem natCast_zmod_ne_zero {p c : ℕ} (hc : 0 < c) (hcp : c < p) :
    ((c : ℕ) : ZMod p) ≠ 0 :=
  fun h => absurd (Nat.le_of_dvd hc ((ZMod.natCast_eq_zero_iff c p).1 h)) (by omega)

theorem nat_eq_of_cast {a b : Nat} (ha : a < 5) (hb : b < 5) (h : (a : ZMod 5) = (b : ZMod 5)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem no_root5_phi12 : ∀ y : ZMod 5, y ^ 4 - y ^ 2 + 1 ≠ 0 := by decide

theorem no_root5_phi18 : ∀ y : ZMod 5, y ^ 6 - y ^ 3 + 1 ≠ 0 := by decide

theorem no_root5_phi8 : ∀ y : ZMod 5, y ^ 4 + 1 ≠ 0 := by decide

theorem no_root5_phi9 : ∀ y : ZMod 5, y ^ 6 + y ^ 3 + 1 ≠ 0 := by decide

theorem not_dvd_of_cast_ne_zero {p M : ℕ} (h : (M : ZMod p) ≠ 0) : ¬ p ∣ M :=
  fun hd => h ((ZMod.natCast_eq_zero_iff M p).mpr hd)

theorem plumb_zmod_half {n : ℕ} [NeZero n] {i j : ZMod n} (hi : 2 * i = 0) (hj : 2 * j = 0)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) : i = j := by
  have key : ∀ k : ZMod n, 2 * k = 0 → k ≠ 0 → 2 * k.val = n := by
    intro k hk hk0
    have h1 : ((2 * k.val : ℕ) : ZMod n) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hk
    have h2 := (ZMod.natCast_eq_zero_iff (2 * k.val) n).mp h1
    have h3 : k.val ≠ 0 := fun h => hk0 ((ZMod.val_eq_zero k).mp h)
    have h4 : k.val < n := ZMod.val_lt k
    exact Nat.eq_of_dvd_of_lt_two_mul (by omega) h2 (by omega)
  have := key i hi hi0
  have := key j hj hj0
  exact ZMod.val_injective n (by omega)

theorem pow_eq_one_multiplicative_zmod (p : ℕ) (m : Multiplicative (ZMod p)) : m ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem pow_eq_one_of_dvd_zmod {a N : ℕ} (h : a ∣ N) (x : Multiplicative (ZMod a)) :
    x ^ N = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr h, zero_mul]

theorem pow_eq_one_zmod {p r : ℕ} (x : Multiplicative (Fin r → ZMod p)) :
    x ^ p = 1 := by
  rw [← ofAdd_toAdd x, ← ofAdd_nsmul]
  have h0 : p • x.toAdd = 0 := by
    funext j
    show p • (x.toAdd j) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [h0, ofAdd_zero]

theorem pow_prime_eq_one_multiplicative (q : ℕ) [NeZero q] (m : Multiplicative (ZMod q)) : m ^ q = 1 := by
  rw [← toAdd_eq_zero, toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem two_mul_eq_zero_iff' {k : ℕ} [NeZero k] (i : ZMod k) (h : i + i = 0) :
    i = 0 ∨ i = ((k / 2 : ℕ) : ZMod k) := by
  have hneg : -i = i := neg_eq_of_add_eq_zero_right h
  rcases (ZMod.neg_eq_self_iff i).mp hneg with h0 | h1
  · left; exact h0
  · right
    have hk2 : k % 2 = 0 := by
      have := ZMod.val_lt i
      omega
    rw [← ZMod.natCast_zmod_val i]
    congr 1
    omega

theorem two_mul_eq_zero_zmod {N : ℕ} [NeZero N] (i : ZMod (2 * N)) (hi : i + i = 0) :
    i = 0 ∨ i = (N : ZMod (2 * N)) := by
  have : NeZero (2 * N) := ⟨by have := NeZero.ne N; omega⟩
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdvd : 2 * N ∣ i.val + i.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, hi]
  obtain ⟨k, hk⟩ := hdvd
  have hlt : i.val < 2 * N := ZMod.val_lt i
  have hk2 : k < 2 := by
    by_contra h
    push Not at h
    have : 2 * N * 2 ≤ 2 * N * k := Nat.mul_le_mul_left (2 * N) h
    omega
  interval_cases k
  · left
    have h0 : i.val = 0 := by omega
    rw [← ZMod.natCast_zmod_val i, h0, Nat.cast_zero]
  · right
    have h1 : i.val = N := by omega
    rw [← ZMod.natCast_zmod_val i, h1]

theorem two_mul_two_pow_pred (n : ℕ) : (2 : ZMod (2 ^ n)) * 2 ^ (n - 1) = 0 := by
  rcases n with _ | n
  · decide
  · rw [Nat.add_sub_cancel, ← pow_succ']
    exact_mod_cast ZMod.natCast_self (2 ^ (n + 1))

theorem two_ne_zero_zmod_pow {n : ℕ} (hn : 2 ≤ n) : (2 : ZMod (2 ^ n)) ≠ 0 := by
  intro h0
  have h : ((2 : ℕ) : ZMod (2 ^ n)) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h
  have h1 := Nat.le_of_dvd (by norm_num) h
  have h2 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

theorem two_pow_add_self (k : ℕ) :
    ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) + ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by
  rw [← Nat.cast_add, ← two_mul, ← pow_succ', ZMod.natCast_self]

theorem two_pow_pred_ne_zero {n : ℕ} (hn : 1 ≤ n) : (2 ^ (n - 1) : ZMod (2 ^ n)) ≠ 0 := by
  intro h
  have h' : ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have hle : 2 ^ n ≤ 2 ^ (n - 1) := Nat.le_of_dvd (by positivity) h'
  have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem zmod5_phi14_ne : ∀ x : ZMod 5, x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1 ≠ 0 := by
  decide

theorem zmod5_phi7_ne : ∀ x : ZMod 5, x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 ≠ 0 := by
  decide

theorem zmod5_pow_five (x : Multiplicative (ZMod 5)) : x ^ 5 = 1 := by revert x; decide

theorem zmod5_two_ne : (2 : ZMod 5) ≠ 0 := by decide

theorem zmod_add_self_eq_zero (N : ℕ) [NeZero N] (j : ZMod (2 * N)) (h : j + j = 0) :
    j = 0 ∨ j = (N : ZMod (2 * N)) := by
  have h1 : ((2 * j.val : ℕ) : ZMod (2 * N)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination h
  have h2 := (ZMod.natCast_eq_zero_iff (2 * j.val) (2 * N)).1 h1
  have h3 : N ∣ j.val := by
    obtain ⟨c, hc⟩ := h2
    exact ⟨c, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by rw [hc]; ring)⟩
  have hv : j.val < 2 * N := ZMod.val_lt j
  obtain ⟨c, hc⟩ := h3
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hc2 : c = 0 ∨ c = 1 := by
    have : c < 2 := by
      by_contra hcon
      push Not at hcon
      have : N * 2 ≤ N * c := Nat.mul_le_mul_left N hcon
      omega
    omega
  rcases hc2 with rfl | rfl
  · left
    have : j.val = 0 := by omega
    rw [← ZMod.natCast_zmod_val j, this]
    simp
  · right
    have : j.val = N := by omega
    rw [← ZMod.natCast_zmod_val j, this]

theorem zmod_phiSix_eq_zero {p q : ℕ} (h : p ∣ q ^ 2 - q + 1) :
    ((q : ℕ) : ZMod p) ^ 2 - ((q : ℕ) : ZMod p) + 1 = 0 := by
  have hle : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have := (ZMod.natCast_eq_zero_iff (q ^ 2 - q + 1) p).2 h
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle, Nat.cast_pow] at this
  exact this

theorem zmod_two_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b; decide

section

open Equiv Subgroup
variable {n : ℕ}

theorem four_ne_zero_zmod (hn : 3 ≤ n) : (4 : ZMod (2 ^ n)) ≠ 0 := by
  rw [show (4 : ZMod (2 ^ n)) = ((4 : ℕ) : ZMod (2 ^ n)) by norm_num, Ne,
    ZMod.natCast_eq_zero_iff]
  intro h
  have h1 := Nat.le_of_dvd (by norm_num) h
  have h2 : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

end

section

open scoped BigOperators
variable {m : ℕ}

end

section

variable {m : ℕ} [NeZero m]

theorem add_self_eq_zero_iff (i : ZMod (2 * m)) : i + i = 0 ↔ i = 0 ∨ i = (m : ZMod (2 * m)) := by
  constructor
  · intro h
    have h2 : ((2 * i.val : ℕ) : ZMod (2 * m)) = 0 := by
      have e1 : ((2 * i.val : ℕ) : ZMod (2 * m)) = (i.val : ZMod (2 * m)) + (i.val : ZMod (2 * m)) := by
        push_cast
        exact two_mul _
      rw [e1, ZMod.natCast_zmod_val]
      exact h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have hm : m ∣ i.val := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).1 h2
    have hlt : i.val < 2 * m := ZMod.val_lt i
    obtain ⟨c, hc⟩ := hm
    have hc2 : c < 2 := by
      by_contra hcon
      have hcon' : 2 ≤ c := not_lt.1 hcon
      have : m * 2 ≤ m * c := Nat.mul_le_mul_left m hcon'
      omega
    interval_cases c
    · left
      have : i.val = 0 := by omega
      exact (ZMod.val_eq_zero i).1 this
    · right
      have h3 : i.val = m := by omega
      have h4 : ((i.val : ℕ) : ZMod (2 * m)) = (m : ZMod (2 * m)) := by rw [h3]
      rwa [ZMod.natCast_zmod_val] at h4
  · rintro (rfl | rfl)
    · simp
    · have h5 : ((m + m : ℕ) : ZMod (2 * m)) = 0 := by
        have : m + m = 2 * m := by omega
        rw [this]
        exact ZMod.natCast_self (2 * m)
      push_cast at h5
      exact h5

end

section

variable {n : ℕ}

theorem n_ne_zero [NeZero n] : (n : ZMod (2 * n)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (NeZero.pos n) h
  have := NeZero.pos n
  omega

end

section

variable {n : ℕ} [NeZero n]

theorem zmod_double_eq_zero {i : ZMod (2 * n)} (h : i + i = 0) : i = 0 ∨ i = n := by
  have h1 : ((2 * i.val : ℕ) : ZMod (2 * n)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination h
  have h2 := (ZMod.natCast_eq_zero_iff (2 * i.val) (2 * n)).mp h1
  have h3 : n ∣ i.val := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) h2
  obtain ⟨c, hc⟩ := h3
  have hlt : i.val < 2 * n := ZMod.val_lt i
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hc2 : c < 2 := by
    by_contra hcc
    push Not at hcc
    have : n * 2 ≤ n * c := Nat.mul_le_mul_left n hcc
    omega
  interval_cases c
  · left
    rw [← ZMod.natCast_zmod_val i, hc]
    simp
  · right
    rw [← ZMod.natCast_zmod_val i, hc]
    simp

end

section

lemma a8g_two_ne_zero : (2 : ZMod 7) ≠ 0 := by decide

theorem burnsideF4k_pa_two_m (m : ℕ) : 2 * (m : ZMod (2 * m)) = 0 := by
  exact_mod_cast ZMod.natCast_self (2 * m)

lemma c2slomqmv_intCast_mul_self {m : ℕ} {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) :
    (δ : ZMod m) * (δ : ZMod m) = 1 := by
  rcases hδ with h | h <;> rw [h] <;> norm_num

lemma c2slomqmv_one_ne_neg_one {m : ℕ} (hm3 : 3 ≤ m) : (1 : ZMod m) ≠ -1 := by
  intro h
  rcases ZMod.neg_one_eq_one_iff.mp h.symm with h' | h' <;> omega

lemma c2slomqmv_one_ne_zero {m : ℕ} (hm3 : 3 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro h
  exact absurd (ZMod.one_eq_zero_iff.mp h) (by omega)

theorem castEq {n : ℕ} {a b : ℕ} (h : a % n = b % n) : (a : ZMod n) = b :=
  (ZMod.natCast_eq_natCast_iff' a b n).2 h

theorem cast_xor (a b : Bool) : (((a ^^ b).toNat : ℕ) : ZMod 2) = a.toNat + b.toNat := by
  cases a <;> cases b <;> decide

lemma delta_add_delta {d : ℕ} (hd : 2 ∣ d) :
    (((d / 2 : ℕ) : ZMod d) + ((d / 2 : ℕ) : ZMod d)) = 0 := by
  have h : d / 2 + d / 2 = d := by omega
  rw [← Nat.cast_add, h, ZMod.natCast_self]

lemma exists_nontrivial_coord {p N : ℕ}
    {v : Fin N → Multiplicative (ZMod p)}
    (hv : ∀ i j, i ≠ j → v i = 1 ∨ v j = 1) (hv1 : v ≠ 1) :
    ∃ i0, v i0 ≠ 1 ∧ ∀ i, i ≠ i0 → v i = 1 := by
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 1 := by
    by_contra h
    push Not at h
    exact hv1 (funext fun i => h i)
  refine ⟨i0, hi0, fun i hi => ?_⟩
  rcases hv i i0 hi with h | h
  · exact h
  · exact absurd h hi0

theorem ggLK_eq_zero_of_comp {ι : Type} {n : ℕ} (e : Fin n ≃ ι) {p : ℕ}
    {κ : ι → ZMod p} (h : (fun j => κ (e j)) = 0) : κ = 0 := by
  funext k
  simpa using congrFun h (e.symm k)

lemma ggQ2x_reflTransGen_const {κ : Type*} (r : κ → κ → Prop) (f : κ → ZMod 3)
    (hstep : ∀ a b, r a b → f a = f b) {a b : κ} (h : Relation.ReflTransGen r a b) :
    f a = f b := by
  induction h with
  | refl => rfl
  | tail hab hbc ih => exact ih.trans (hstep _ _ hbc)

theorem k7_cast_mod (n : ℕ) : ((n % 5 : ℕ) : ZMod 5) = n := ZMod.natCast_mod n 5

lemma kHK_cast_eq_zero_of_mod_eq {p : ℕ} {x : ℕ} (h : x % p = 0) :
    (x : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff x p).mpr (Nat.dvd_of_mod_eq_zero h)

lemma kHK_mod_eq_of_cast_eq {p : ℕ} {x y : ℕ} (h : (x : ZMod p) = (y : ZMod p)) :
    x % p = y % p := (ZMod.natCast_eq_natCast_iff' x y p).mp h

lemma l05nNB_natCast_mod_ne_zero {p x : ℕ} (hx : x % p ≠ 0) : (x : ZMod p) ≠ 0 := by
  intro h0
  exact hx (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff x p).mp h0))

theorem latw_single_cast {p : ℕ} {N : Type} [DecidableEq N] (k i : N) :
    (((Pi.single k (1 : ℤ) : N → ℤ) i : ℤ) : ZMod p) =
      (Pi.single k (1 : ZMod p) : N → ZMod p) i := by
  rw [Pi.single_apply, Pi.single_apply]
  by_cases h : i = k
  · rw [ite_eq_left h, ite_eq_left h]; exact Int.cast_one
  · rw [ite_eq_right h, ite_eq_right h]; exact Int.cast_zero

theorem levTwoS2b_sign_symm {p : ℕ} {x y : ZMod p} (h : x = y ∨ x = -y) :
    y = x ∨ y = -x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · refine Or.inr ?_
    rw [h]; ring

theorem levTwoS2b_sign_trans {p : ℕ} {x y c₀ : ZMod p}
    (hxy : x = y ∨ x = -y) (hx : x = c₀ ∨ x = -c₀) : y = c₀ ∨ y = -c₀ := by
  rcases hxy with h | h
  · rcases hx with hx | hx
    · exact Or.inl (h.symm.trans hx)
    · exact Or.inr (h.symm.trans hx)
  · rcases hx with hx | hx
    · refine Or.inr ?_
      calc y = -x := by rw [h]; ring
        _ = -c₀ := by rw [hx]
    · refine Or.inl ?_
      calc y = -x := by rw [h]; ring
        _ = c₀ := by rw [hx]; ring

theorem m4_cube : ∀ b : Multiplicative (ZMod 4), b * b * b = 1 → b = 1 := by decide

theorem m4m4_sq : ∀ b c : Multiplicative (ZMod 4), ¬(b = 1 ∧ c = 1) → b * b = 1 →
    c * c = 1 → b = Multiplicative.ofAdd 2 ∧ c = 1 ∨ b = 1 ∧ c = Multiplicative.ofAdd 2 ∨
      b = Multiplicative.ofAdd 2 ∧ c = Multiplicative.ofAdd 2 := by
  decide

theorem mem_zmod3 (t : ZMod 3) : t ∈ ([0, 1, 2] : List (ZMod 3)) := by
  revert t
  decide

lemma multiplicative_pow_eq_one {m p : ℕ} (t : Multiplicative (Fin m → ZMod p)) : t ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  funext i
  simp [nsmul_eq_mul]

theorem natCast_eq_one_iff_dvd {p n : ℕ} (hn : 1 ≤ n) :
    ((n : ℕ) : ZMod p) = 1 ↔ p ∣ n - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hn, Nat.cast_one, sub_eq_zero]

theorem natCast_inj3 {m n : ℕ} (hm : m < 3) (hn : n < 3) :
    (m : ZMod 3) = n ↔ m = n := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn]

lemma nat_of_cast_zero {m : ℕ} (hm : m < 5) (h : (m : ZMod 5) = 0) : m = 0 :=
  Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff m 5).mp h) hm

theorem p8b_z2_eq : ∀ c d : ZMod 2, c + d = 0 → c = d := by decide

theorem pow_eq_one_of_dvd {r n : ℕ} (h : r ∣ 2 ^ n - 1) : (2 : ZMod r) ^ n = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero] at h
  simpa using h

theorem pow_eq_one_of_fin {p k : ℕ} (f : Fin k → Multiplicative (ZMod p)) : f ^ p = 1 := by
  funext i
  rw [Pi.pow_apply, Pi.one_apply, ← ofAdd_toAdd (f i), ← ofAdd_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, ofAdd_zero]

theorem pow_prime_eq_one {p : ℕ} (g : Fin 3 → Multiplicative (ZMod p)) : g ^ p = 1 := by
  funext m
  rw [Pi.pow_apply, Pi.one_apply, ← ofAdd_toAdd (g m), ← ofAdd_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, ofAdd_zero]

lemma pww2_cast_sigma_coord (p a b : ℕ) (hp : 0 < p) :
    (((a % p + (p - b % p)) % p : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (le_of_lt (Nat.mod_lt b hp))]
  rw [ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self]
  ring

theorem rK_std_arith : ∀ c t4 t5 : ZMod 3, c * t4 - t5 ≠ 0 →
    t4 * (c * t5 - c * c * t4) + t5 * (c * t4 - t5) = 2 ∧
      (c * t5 - c * c * t4) + (c * t4 - t5) * c = 0 := by
  decide +kernel

lemma sq_add_one_eq_zero_zmod {p q : ℕ} (hpd : p ∣ q ^ 2 + 1) : (q : ZMod p) ^ 2 + 1 = 0 := by
  have h := (CharP.cast_eq_zero_iff (ZMod p) p _).2 hpd
  push_cast at h
  exact h

theorem tch_E_two_ne_zero {p : ℕ} (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

theorem tnw_cast_refl_coord (p a b : Nat) (hp : 0 < p) :
    (((a + (p - b % p)) % p : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (le_of_lt (Nat.mod_lt b hp)), ZMod.natCast_mod,
    ZMod.natCast_self]
  ring

theorem two_eq_zero_zmod2 : (2 : ZMod 2) = 0 := rfl

lemma two_mul_eq_zero_zmod_pow {m : ℕ} (hm : 1 ≤ m) (x : ZMod (2 ^ m)) :
    2 * x = 0 → x = 0 ∨ x = ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by
  intro h
  have hval : ZMod.val (2 * x) = 0 := by
    simpa using congrArg ZMod.val h
  have hnat : (2 * x : ZMod (2 ^ m)) = (((2 * x.val : ℕ) : ZMod (2 ^ m))) := by
    rw [← ZMod.natCast_zmod_val x]
    norm_num
  rw [hnat] at hval
  rw [ZMod.val_natCast] at hval
  have hdvd : 2 ^ m ∣ 2 * x.val := Nat.dvd_iff_mod_eq_zero.mpr hval
  rcases hdvd with ⟨t, ht⟩
  have hlt : 2 * x.val < 2 * 2 ^ m := by
    have hxlt : x.val < 2 ^ m := ZMod.val_lt x
    nlinarith
  have htlt : t < 2 := by
    nlinarith
  interval_cases t
  · left
    have hx0 : x.val = 0 := by nlinarith
    rw [← ZMod.natCast_zmod_val x, hx0]
    norm_num
  · right
    have hmm : 2 * 2 ^ (m - 1) = 2 ^ m := by
      rw [mul_comm, ← pow_succ]
      congr 1
      omega
    have hxpow : x.val = 2 ^ (m - 1) := by
      nlinarith [hmm]
    rw [← ZMod.natCast_zmod_val x, hxpow]

theorem two_pow_eq_neg_one_zmod {r n : ℕ} (hrn : r ∣ 2 ^ n + 1) : (2 : ZMod r) ^ n = -1 := by
  have h : ((2 ^ n + 1 : ℕ) : ZMod r) = 0 := (CharP.cast_eq_zero_iff (ZMod r) r _).2 hrn
  push_cast at h
  linear_combination h

theorem z4_pow_four : ∀ m : Multiplicative (ZMod 4), m ^ 4 = 1 := by decide

theorem zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

lemma zmod_eq_one_of_dvd_sub_one {p a : ℕ} (h : p ∣ a - 1) (ha : 1 ≤ a) :
    (a : ZMod p) = 1 := by
  have h0 : ((a - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (a - 1) p).mpr h
  rw [Nat.cast_sub ha, Nat.cast_one, sub_eq_zero] at h0
  exact h0

lemma zmod_half_add_self {m : ℕ} (hm : 1 ≤ m) :
    (2 : ZMod (2 ^ m)) ^ (m - 1) + (2 : ZMod (2 ^ m)) ^ (m - 1) = 0 := by
  have hpow : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
    calc
      2 ^ (m - 1) + 2 ^ (m - 1) = 2 * 2 ^ (m - 1) := by ring
      _ = 2 ^ m := by
        rw [← pow_succ']
        congr 1
        omega
  have hcast : ((2 ^ (m - 1) + 2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
    rw [hpow, ZMod.natCast_self]
  have hcast2 : ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = (2 : ZMod (2 ^ m)) ^ (m - 1) := by
    rw [Nat.cast_pow]
    norm_num
  simpa [Nat.cast_add, hcast2] using hcast

theorem zmod_seven_cases : ∀ z : ZMod 7,
    z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 := by decide

section

variable {p : ℕ} {e : ℕ} {r : ℕ}

theorem pow_pPow_eq_one_pi (v : Fin r → Multiplicative (ZMod (p ^ e))) : v ^ (p ^ e) = 1 := by
  funext i
  show (v i) ^ (p ^ e) = 1
  have : Multiplicative.toAdd (v i ^ (p ^ e)) = 0 := by
    rw [toAdd_pow]
    simp
  exact Multiplicative.toAdd.injective (by simp)

end

end

end CFSG

end

namespace CFSG.Monster.Spin

end CFSG.Monster.Spin

namespace CFSG.LocalAnalysis.WeakClosure81

public lemma c2slomqmv_neg_one_ne_zero {m : ℕ} (hm3 : 3 ≤ m) : (-1 : ZMod m) ≠ 0 :=
  neg_ne_zero.mpr (c2slomqmv_one_ne_zero hm3)

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81

public lemma c2slomqmv_cast_mul {m : ℕ} {σ δ : ℤ} (hδ : δ = 1 ∨ δ = -1) :
    ((σ * δ : ℤ) : ZMod m) * (δ : ZMod m) = (σ : ZMod m) := by
  rw [Int.cast_mul]
  calc (σ : ZMod m) * (δ : ZMod m) * (δ : ZMod m)
      = (σ : ZMod m) * ((δ : ZMod m) * (δ : ZMod m)) := by ring
    _ = (σ : ZMod m) * 1 := by rw [c2slomqmv_intCast_mul_self hδ]
    _ = (σ : ZMod m) := by ring

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.KC.KStep.LawAux

public theorem two_pow_mod (n a : ℕ) : (2 : ZMod (2 ^ n - 1)) ^ (a % n) = 2 ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a n]
  rw [pow_add, pow_mul, two_pow_one, one_pow, one_mul]

end CFSG.KC.KStep.LawAux

namespace CFSG.GorensteinWalter

public lemma _root_.CFSG.OddStandard.ONan76.neg_two_pow_pred {m : ℕ} (hm : 1 ≤ m) :
    -((2 : ZMod (2 ^ m)) ^ (m - 1)) = (2 : ZMod (2 ^ m)) ^ (m - 1) := by
  rw [neg_eq_iff_add_eq_zero]
  exact zmod_half_add_self hm

end CFSG.GorensteinWalter

namespace CFSG.LocalAnalysis.WeakClosure81

public lemma c2slomqmv_pm_cast_ne_zero {m : ℕ} (hm3 : 3 ≤ m) {z : ℤ}
    (hz : z = 1 ∨ z = -1) : (z : ZMod m) ≠ 0 := by
  rcases hz with h | h <;> rw [h]
  · simpa using c2slomqmv_one_ne_zero hm3
  · simpa using c2slomqmv_neg_one_ne_zero hm3

end CFSG.LocalAnalysis.WeakClosure81
