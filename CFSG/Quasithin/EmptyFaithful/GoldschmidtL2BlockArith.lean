module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
import CFSG.Mathlib.Algebra.Ring.Parity

public section

namespace CFSG.Quasithin.GoldL2

open Matrix

def unitri3 (K : Type) [Field K] : SpecialLinearGroup (Fin 3) K :=
  ⟨!![1, 1, 0; 0, 1, 1; 0, 0, 1], by simp [det_fin_three]⟩

theorem unitri3_sq (K : Type) [Field K] [CharP K 2] :
    ((unitri3 K ^ 2 : SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      !![1, 0, 1; 0, 1, 0; 0, 0, 1] := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [sq, SpecialLinearGroup.coe_mul]
  show !![(1 : K), 1, 0; 0, 1, 1; 0, 0, 1] * !![(1 : K), 1, 0; 0, 1, 1; 0, 0, 1] = _
  simp only [Matrix.mul_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linear_combination h2

theorem unitri3_pow_four (K : Type) [Field K] [CharP K 2] : unitri3 K ^ 4 = 1 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h4 : unitri3 K ^ 4 = (unitri3 K ^ 2) * (unitri3 K ^ 2) := by rw [← pow_add]
  apply Subtype.ext
  rw [h4, SpecialLinearGroup.coe_mul, unitri3_sq, SpecialLinearGroup.coe_one]
  simp only [Matrix.mul_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination h2

theorem unitri3_sq_ne_one (K : Type) [Field K] [CharP K 2] : unitri3 K ^ 2 ≠ 1 := by
  intro h
  have := congrArg (fun x : SpecialLinearGroup (Fin 3) K => (x : Matrix (Fin 3) (Fin 3) K) 0 2) h
  simp only [unitri3_sq, SpecialLinearGroup.coe_one] at this
  simp at this

theorem sl2_card_ne_sp4 {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (h : 2 ^ a * (4 ^ a - 1) = (2 ^ b) ^ 4 * (((2 ^ b) ^ 2 - 1) * ((2 ^ b) ^ 4 - 1))) : False := by
  have hq : 4 ≤ 2 ^ b := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have hodd2 : Odd ((2 ^ b) ^ 2 - 1) := by
    have : (2 ^ b) ^ 2 = 4 ^ b := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]; exact odd_four_pow_sub_one (by omega)
  have hodd4 : Odd ((2 ^ b) ^ 4 - 1) := by
    have : (2 ^ b) ^ 4 = 4 ^ (2 * b) := by
      rw [← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    rw [this]; exact odd_four_pow_sub_one (by omega)
  have e : (2 ^ b) ^ 4 = 2 ^ (4 * b) := by rw [← pow_mul, mul_comm]
  have h' : 2 ^ a * (4 ^ a - 1) = 2 ^ (4 * b) * (((2 ^ b) ^ 2 - 1) * ((2 ^ b) ^ 4 - 1)) := by
    rw [h, e]
  obtain ⟨h1, h2⟩ := two_pow_mul_odd_eq (odd_four_pow_sub_one (by omega)) (hodd2.mul hodd4) h'
  subst h1
  have e4 : 4 ^ (4 * b) = ((2 ^ b) ^ 4) ^ 2 := by
    rw [← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring_nf
  rw [e4] at h2
  set q := 2 ^ b with hqdef
  have hq1 : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hq3 : 1 ≤ (q ^ 4) ^ 2 := Nat.one_le_pow _ _ (by omega)
  zify [hq1, hq2, hq3] at h2
  have hqz : (4 : ℤ) ≤ q := by exact_mod_cast hq
  have h6 : (0 : ℤ) < (q : ℤ) ^ 6 := by positivity
  have h4 : (0 : ℤ) < (q : ℤ) ^ 4 := by positivity
  have h2' : (16 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith
  ring_nf at h2
  nlinarith

theorem sl2_card_ne_fixed {n c : ℕ} (hn : 3 ≤ n)
    (hc : c = 60 ∨ c = 360 ∨ c = 2520 ∨ c = 20160 ∨ c = 9999360) : 2 ^ n * (4 ^ n - 1) ≠ c := by
  intro h
  by_cases h12 : 12 ≤ n
  · have h1 : 2 ^ 12 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h12
    have h2 : 4 ^ 12 ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) h12
    have h3 : 2 ^ 12 * (4 ^ 12 - 1) ≤ 2 ^ n * (4 ^ n - 1) :=
      Nat.mul_le_mul h1 (Nat.sub_le_sub_right h2 1)
    norm_num at h3
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega
  · push Not at h12
    interval_cases n <;> rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num at h

end CFSG.Quasithin.GoldL2
