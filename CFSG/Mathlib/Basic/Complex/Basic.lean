module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real

/-!
# Supplementary lemmas for `Mathlib.Basic.Complex.Basic`

Lemmas about notions from `Mathlib.Basic.Complex.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem cast_sign_sq {p : ℤ} (hp : p = 1 ∨ p = -1) : (p : ℂ) ^ 2 = 1 := by
  rcases hp with rfl | rfl <;> norm_num

theorem comp_equiv_eq_one_iff {A B : Type*} (e : A ≃ B) (θ : B → ℂ) :
    (fun y => θ (e y)) = (1 : A → ℂ) ↔ θ = (1 : B → ℂ) := by
  refine ⟨fun h => funext fun x => ?_, fun h => by rw [h]; rfl⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  exact congrFun h y

theorem neg_one_units_ne : (-1 : ℂˣ) ≠ 1 := by
  intro h
  have := congrArg Units.val h
  norm_num at this

theorem units_eq_one_or_neg_one_of_sq {u : ℂˣ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have h' : ((u : ℂ) - 1) * ((u : ℂ) + 1) = 0 := by
    have : ((u ^ 2 : ℂˣ) : ℂ) = 1 := by rw [h]; rfl
    push_cast at this
    linear_combination this
  rcases mul_eq_zero.mp h' with h1 | h1
  · left
    apply Units.ext
    simp only [Units.val_one]
    linear_combination h1
  · right
    apply Units.ext
    simp only [Units.val_neg, Units.val_one]
    linear_combination h1

section

open scoped ComplexConjugate in
set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem eq_of_mul_conj_eq_one {ε δ : ℂ} (hδ : δ = 1 ∨ δ = -1) (h : ε * conj δ = 1) :
    ε = δ := by
  rcases hδ with rfl | rfl
  · simpa using h
  · have h' : -ε = 1 := by simpa using h
    linear_combination -h'

theorem normSq_add_sub_self_gt_two_of_normSq_one_pf39
    {c δ : ℂ} (hc : c ≠ 0) (hδ : Complex.normSq δ = 1) :
    (2 : ℝ) < Complex.normSq (c + δ) + Complex.normSq (c - δ) +
      Complex.normSq c := by
  have hcpos : 0 < Complex.normSq c := by
    have hnonneg := Complex.normSq_nonneg c
    have hne : Complex.normSq c ≠ 0 := by
      intro h0
      exact hc ((Complex.normSq_eq_zero).mp h0)
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  rw [Complex.normSq_add, Complex.normSq_sub, hδ]
  nlinarith

theorem one_le_normSq_intCast_of_ne_zero
    (z : ℤ) (hz : (z : ℂ) ≠ 0) :
    (1 : ℝ) ≤ Complex.normSq (z : ℂ) := by
  have hz0 : z ≠ 0 := by
    intro hz0
    apply hz
    simp [hz0]
  have hzz : (1 : ℤ) ≤ z * z := by
    have hpos : 0 < z * z := (mul_self_pos).2 hz0
    omega
  have hreal : (1 : ℝ) ≤ (z : ℝ) * (z : ℝ) := by
    exact_mod_cast hzz
  simpa [Complex.normSq, pow_two] using hreal

theorem section14_normSq_ge_one_of_intCast_ne_zero_for_oddScalarProduct
    (n : ℤ) (hn : n ≠ 0) :
    (1 : ℝ) ≤ Complex.normSq (n : ℂ) := by
    rw [Complex.normSq_intCast]
    have hnabs : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    have hnabs_real : (1 : ℝ) ≤ (|n| : ℝ) := by exact_mod_cast hnabs
    have hsq : (1 : ℝ) ≤ (|n| : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((|n| : ℝ) - 1)]
    have habs_sq : ((|n| : ℝ) ^ 2) = (n : ℝ) ^ 2 := by
      rw [sq_abs]
    nlinarith

end

end CFSG
