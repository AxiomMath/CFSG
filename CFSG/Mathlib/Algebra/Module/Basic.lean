module

public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit

/-!
# Supplementary lemmas for `Mathlib.Algebra.Module.Basic`

Lemmas about notions from `Mathlib.Algebra.Module.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix
variable {F : Type} [Field F]

theorem exists_smul_of_det_eq_zero {v w : Fin 2 → F} (hv : v ≠ 0)
    (hd : v 0 * w 1 - v 1 * w 0 = 0) : ∃ l : F, w = l • v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      ext i
      fin_cases i <;> simp [h0, h1]
    refine ⟨w 1 / v 1, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_left h1
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp
  · refine ⟨w 0 / v 0, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination hd

end

section

theorem lines_smul_cancel {F : Type} [Field F] {v : Fin 2 → F} (hv : v ≠ 0) {a b : F}
    (h : a • v = b • v) : a = b := by
  have h' : (a - b) • v = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h' with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 hv

theorem qTwoChartTwoThree_single_smul {F : Type} [Field F] {n : ℕ} (i0 : Fin n) (x : F) :
    (Pi.single i0 x : Fin n → F) = x • (Pi.single i0 1 : Fin n → F) := by
  funext k
  by_cases hk : k = i0
  · subst hk; simp
  · simp [hk]

section

open scoped Matrix
variable {n : ℕ} {F : Type} [Field F]

theorem schur_eq_of_smul_add {a c : Fin n ⊕ Fin n → F} (hc : ∀ l : F, c ≠ l • a)
    {s s' l l' : F} (h : s • c + l • a = s' • c + l' • a) : s = s' := by
  by_contra hne
  have hsub : s - s' ≠ 0 := sub_ne_zero.2 hne
  apply hc ((s - s')⁻¹ * (l' - l))
  have h1 : (s - s') • c = (l' - l) • a := by linear_combination (norm := module) h
  calc c = (s - s')⁻¹ • ((s - s') • c) := by rw [smul_smul, inv_mul_cancel₀ hsub, one_smul]
    _ = ((s - s')⁻¹ * (l' - l)) • a := by rw [h1, smul_smul]

end

end

end CFSG
