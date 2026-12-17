module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Computability.Reduce
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Ineq
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.SimpLemmas
public import Mathlib.Tactic.IntervalCases

/-!
# Supplementary lemmas for `Mathlib.Data.Int.Init`

Lemmas about notions from `Mathlib.Data.Int.Init` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem arith_conds (P B a : ℤ) (hP : 4 ≤ P) (hPe : 2 ∣ P) (hB1 : 1 ≤ B) (hB2 : 2 * B ≤ P)
    (hBp : B = 1 ∨ 2 ∣ B) (_ha0 : 0 < a) (haM : a < P - 1) (haB : B < a)
    (hd1 : a + B ≠ P - 1) (hd2 : 2 * a + P ≠ 2 * P - 2) (hd3 : 2 ∣ B → 2 * a + B ≠ 2 * P - 2)
    (hd4 : a + 2 * B ≠ P - 1) (hd5 : a + 1 ≠ P - 1)
    (hf1 : 2 * a ≠ P) (hf2 : 2 * a ≠ B) (hf3 : a ≠ 2 * B) (hf4 : a ≠ 1) :
    ¬ (P - 1 ∣ a) ∧ ¬ (P - 1 ∣ a - B) ∧ ¬ (P - 1 ∣ a + B) ∧ ¬ (P - 1 ∣ 2 * a - B) ∧
      ¬ (P - 1 ∣ 2 * a + B) ∧ ¬ (P - 1 ∣ a - 2 * B) ∧ ¬ (P - 1 ∣ a + 2 * B) := by
  have hM : 3 ≤ P - 1 := by omega
  obtain ⟨Q, hQ⟩ := hPe
  have hBp' : B = 1 ∨ ∃ C, B = 2 * C := by
    rcases hBp with h | ⟨C, hC⟩
    · exact Or.inl h
    · exact Or.inr ⟨C, hC⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h1 : 0 < c := by nlinarith
    have h2 : c < 1 := by nlinarith
    omega
  · rintro ⟨c, hc⟩
    have h1 : 0 < c := by nlinarith
    have h2 : c < 1 := by nlinarith
    omega
  · rintro ⟨c, hc⟩
    have h1 : 0 < c := by nlinarith
    have h2 : c < 2 := by nlinarith
    have : c = 1 := by omega
    subst this
    apply hd1; linarith
  · rintro ⟨c, hc⟩
    have h1 : 0 < c := by nlinarith
    have h2 : c < 2 := by nlinarith
    have : c = 1 := by omega
    subst this
    rcases hBp' with rfl | ⟨C, hC⟩
    · apply hf1; omega
    · omega
  · rintro ⟨c, hc⟩
    have h1 : 0 < c := by nlinarith
    have h2 : c < 3 := by nlinarith
    have : c = 1 ∨ c = 2 := by omega
    rcases this with rfl | rfl
    · rcases hBp' with rfl | ⟨C, hC⟩
      · apply hd2; omega
      · omega
    · rcases hBp' with rfl | ⟨C, hC⟩
      · omega
      · apply hd3 ⟨C, by omega⟩; omega
  · rintro ⟨c, hc⟩
    have h1 : -2 < c := by nlinarith
    have h2 : c < 1 := by nlinarith
    have : c = 0 ∨ c = -1 := by omega
    rcases this with rfl | rfl
    · apply hf3; omega
    · apply hf4; omega
  · rintro ⟨c, hc⟩
    have h1 : 0 < c := by nlinarith
    have h2 : c < 3 := by nlinarith
    have : c = 1 ∨ c = 2 := by omega
    rcases this with rfl | rfl
    · apply hd4; omega
    · apply hd5; omega

theorem cop_of_lin {a b : ℕ} (u v : ℤ) (h : u * a + v * b = 1) : Nat.Coprime a b :=
  Nat.isCoprime_iff_coprime.1 ⟨u, v, h⟩

theorem dvd_of_natMod {p : ℕ} (hp : 0 < p) (i : ℤ) (h : p ∣ (i % p).toNat) : (p : ℤ) ∣ i := by
  have hlt : (i % p).toNat < p := by
    have h1 : i % p < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
    have h2 : (0 : ℤ) ≤ i % p := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
    omega
  have h0 : (i % p).toNat = 0 := Nat.eq_zero_of_dvd_of_lt h hlt
  have h2 : (0 : ℤ) ≤ i % p := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  exact Int.dvd_of_emod_eq_zero (by omega)

theorem int_dvd_sub_add_one {p q r : ℕ} (hr : r ≤ q) (h : p ∣ q - r + 1) :
    (p : ℤ) ∣ (q : ℤ) - r + 1 := by
  have := Int.natCast_dvd_natCast.2 h
  rwa [Nat.cast_add, Nat.cast_sub hr, Nat.cast_one] at this

theorem int_dvd_sub_one {p q : ℕ} (hq : 1 ≤ q) (h : p ∣ q - 1) : (p : ℤ) ∣ (q : ℤ) - 1 := by
  have := Int.natCast_dvd_natCast.2 h
  rwa [Nat.cast_sub hq, Nat.cast_one] at this

theorem mul_self_of_sign {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> norm_num

theorem sign_mul_sign {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem sign_pos_eq {γ γ' x x' : ℤ} (hγ : γ = 1 ∨ γ = -1) (hγ' : γ' = 1 ∨ γ' = -1)
    (hx : 0 < x) (hx' : 0 < x') (h : γ * x = γ' * x') : γ = γ' ∧ x = x' := by
  rcases hγ with rfl | rfl <;> rcases hγ' with rfl | rfl <;> constructor <;> linarith

section

theorem ind_mul (k i : Nat) (F : Int) :
    (if k = i then (1 : Int) else 0) * F = if i = k then F else 0 := by
  by_cases h : k = i
  · simp [h]
  · simp [h, Ne.symm h]

theorem int_cases_of_mul_self_le_two {x : ℤ} (h : x * x ≤ 2) : x = -1 ∨ x = 0 ∨ x = 1 := by
  have h1 : -1 ≤ x := by nlinarith
  have h2 : x ≤ 1 := by nlinarith
  omega

theorem int_mul_pred_nonneg_pf54 (n : Int) :
    0 ≤ n * (n - 1) := by
  rcases le_or_gt n 0 with hn | hn
  · have hpred : n - 1 ≤ 0 := by omega
    exact mul_nonneg_of_nonpos_of_nonpos hn hpred
  · have hnonneg : 0 ≤ n := le_of_lt hn
    have hpred : 0 ≤ n - 1 := by omega
    exact mul_nonneg hnonneg hpred

lemma int_natAbs_eq_one_iff {z : Int} (hz : Int.natAbs z = 1) :
    z = 1 ∨ z = -1 := by
  simpa using (Int.natAbs_eq_iff.mp hz)

lemma lr7ep_mul_eq_three {a b : ℤ} (ha : a < 0) (hb : b < 0) (h : a * b = 3) :
    a = -1 ∨ a = -3 := by
  have hb1 : b ≤ -1 := by omega
  have hge : -3 ≤ a := by nlinarith [h, ha, hb1]
  have hle : a ≤ -1 := by omega
  interval_cases a <;> omega

theorem nat_dvd_abs_of_int_dvd {p : ℕ} {x : ℤ} (h : (p : ℤ) ∣ x) : p ∣ x.natAbs := by
  have h' := Int.natAbs_dvd_natAbs.mpr h
  rwa [Int.natAbs_natCast] at h'

theorem neg_sign {s : ℤ} (hs : s = 1 ∨ s = -1) : -s = 1 ∨ -s = -1 := by
  rcases hs with rfl | rfl <;> norm_num

theorem one_le_mul_self_of_ne_zero {x : ℤ} (h : x ≠ 0) : 1 ≤ x * x := by
  have := mul_self_pos.mpr h
  omega

end

end CFSG
