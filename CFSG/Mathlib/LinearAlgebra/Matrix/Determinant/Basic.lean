module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.Determinant.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem det_fin_four {K : Type*} [CommRing K] (M : Matrix (Fin 4) (Fin 4) K) : M.det =
    M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1)
      + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1))
    - M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
      + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0))
    + M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
      + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0))
    - M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)
      + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem eq_neg_one_of_sq_eq_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M * M = 1) (hdet : M.det = 1) (hM1 : M ≠ 1) :
    M = -1 := by
  have e11 := congrFun (congrFun hM 0) 0
  have e12 := congrFun (congrFun hM 0) 1
  have e21 := congrFun (congrFun hM 1) 0
  have e22 := congrFun (congrFun hM 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e11 e12 e21 e22
  rw [Matrix.det_fin_two] at hdet
  have hsa : M 0 0 * (M 0 0 + M 1 1) = 2 := by linear_combination e11 + hdet
  have hs : M 0 0 + M 1 1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsa
    exact h2 hsa.symm
  have hb : M 0 1 = 0 := by
    have : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination e12
    exact (mul_eq_zero.mp this).resolve_right hs
  have hc : M 1 0 = 0 := by
    have : M 1 0 * (M 0 0 + M 1 1) = 0 := by linear_combination e21
    exact (mul_eq_zero.mp this).resolve_right hs
  rw [hb, hc] at e11 e22 hdet
  have ha0 : M 0 0 ≠ 0 := by
    intro h
    rw [h] at e11
    simp at e11
  have had : M 0 0 = M 1 1 := by
    have : M 0 0 * (M 0 0 - M 1 1) = 0 := by linear_combination e11 - hdet
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha0)
  have ha : (M 0 0 - 1) * (M 0 0 + 1) = 0 := by linear_combination e11
  rcases mul_eq_zero.mp ha with h | h
  · exfalso
    apply hM1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, ← had, sub_eq_zero.mp h]
  · have h' : M 0 0 = -1 := eq_neg_of_add_eq_zero_left h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, ← had, h']

theorem eq_one_or_neg_of_sq {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {S : Matrix (Fin 2) (Fin 2) K} (hS : S * S = 1) (hdet : S.det = 1) : S = 1 ∨ S = -1 := by
  have e00 := congrFun (congrFun hS 0) 0
  have e01 := congrFun (congrFun hS 0) 1
  have e10 := congrFun (congrFun hS 1) 0
  have e11 := congrFun (congrFun hS 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  rw [Matrix.det_fin_two] at hdet
  by_cases had : S 0 0 + S 1 1 = 0
  · exfalso
    apply h2
    linear_combination S 0 0 * had - e00 - hdet
  · have hb : S 0 1 = 0 := by
      have : S 0 1 * (S 0 0 + S 1 1) = 0 := by linear_combination e01
      exact (mul_eq_zero.mp this).resolve_right had
    have hc : S 1 0 = 0 := by
      have : S 1 0 * (S 0 0 + S 1 1) = 0 := by linear_combination e10
      exact (mul_eq_zero.mp this).resolve_right had
    have hda : S 1 1 = S 0 0 := by
      linear_combination S 0 0 * hdet - S 1 1 * e00 + S 0 0 * S 1 0 * hb + S 1 1 * S 1 0 * hb
    have ha : (S 0 0 - 1) * (S 0 0 + 1) = 0 := by
      linear_combination e00 - S 1 0 * hb
    have hS1 : S = Matrix.scalar (Fin 2) (S 0 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, hda, Matrix.scalar_apply]
    rcases mul_eq_zero.mp ha with h | h
    · left
      rw [hS1, show S 0 0 = 1 by linear_combination h, map_one]
    · right
      rw [hS1, show S 0 0 = -1 by linear_combination h, map_neg, map_one]

theorem eq_one_or_neg_one_of_sq {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) K} (hdet : A.det = 1) (hA : A * A = 1) : A = 1 ∨ A = -1 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : K, A = !![a, b; c, d] :=
    ⟨A 0 0, A 0 1, A 1 0, A 1 1, Matrix.eta_fin_two A⟩
  simp only [Matrix.det_fin_two_of] at hdet
  have e00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) hA
  have e01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hA
  have e10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) hA
  have e11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) hA
  simp at e00 e01 e10 e11
  have hsum : a + d ≠ 0 := by
    intro hs
    have : a * (a + d) = 2 := by linear_combination hdet + e00
    rw [hs] at this
    exact h2 (by linear_combination -this)
  have hb : b = 0 := by
    have : b * (a + d) = 0 := by linear_combination e01
    exact (mul_eq_zero.mp this).resolve_right hsum
  have hc : c = 0 := by
    have : c * (a + d) = 0 := by linear_combination e10
    exact (mul_eq_zero.mp this).resolve_right hsum
  subst hb hc
  have had : a = d := by
    have : (a - d) * (a + d) = 0 := by linear_combination e00 - e11
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hsum)
  subst had
  have ha : a * a = 1 := by linear_combination e00
  rcases mul_self_eq_one_iff.mp ha with h | h
  · left
    subst h
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · right
    subst h
    ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem exists_perm_ne_zero {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]
    {M : Matrix m m R} (h : M.det ≠ 0) : ∃ σ : Equiv.Perm m, ∀ i, M (σ i) i ≠ 0 := by
  rw [Matrix.det_apply] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ, fun i hi => hσ ?_⟩
  have h0 : ∏ j, M (σ j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [h0, smul_zero]

theorem fin_two_eq_one_or_eq_neg_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) K} (hM : M * M = 1) (hdet : M.det = 1) : M = 1 ∨ M = -1 := by
  have entry : ∀ i j, (M * M) i j = (1 : Matrix (Fin 2) (Fin 2) K) i j := fun i j => by rw [hM]
  have e00 := entry 0 0
  have e01 := entry 0 1
  have e10 := entry 1 0
  have e11 := entry 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e00 e01 e10 e11
  rw [Matrix.det_fin_two] at hdet
  have hs : M 0 0 + M 1 1 ≠ 0 := by
    intro h
    have h' : M 0 0 * (M 0 0 + M 1 1) = 2 := by linear_combination e00 + hdet
    rw [h, mul_zero] at h'
    exact h2 h'.symm
  have hb : M 0 1 = 0 := by
    have h' : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination e01
    exact (mul_eq_zero.mp h').resolve_right hs
  have hc : M 1 0 = 0 := by
    have h' : M 1 0 * (M 0 0 + M 1 1) = 0 := by linear_combination e10
    exact (mul_eq_zero.mp h').resolve_right hs
  rw [hb, hc] at e00 hdet
  have had : M 0 0 = M 1 1 := by linear_combination M 1 1 * e00 - M 0 0 * hdet
  have ha : M 0 0 * M 0 0 = 1 := by linear_combination e00
  rcases mul_self_eq_one_iff.mp ha with h1 | h1
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, h1, ← had]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, h1, ← had]

theorem fin_two_sq_eq_one_of_det {k : Type*} [Field k] {M : Matrix (Fin 2) (Fin 2) k}
    (h2 : (2 : k) ≠ 0) (hM : M * M = 1) (hdet : M.det = 1) : M = 1 ∨ M = -1 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, M = !![a, b; c, d] :=
    ⟨M 0 0, M 0 1, M 1 0, M 1 1, Matrix.eta_fin_two M⟩
  rw [Matrix.det_fin_two_of] at hdet
  rw [Matrix.mul_fin_two, Matrix.one_fin_two] at hM
  have e00 := congrFun (congrFun hM 0) 0
  have e01 := congrFun (congrFun hM 0) 1
  have e10 := congrFun (congrFun hM 1) 0
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at e00 e01 e10
  have hs : a + d ≠ 0 := fun hs => h2 (by linear_combination -e00 - hdet + a * hs)
  have hb : b = 0 :=
    (mul_eq_zero.1 (show b * (a + d) = 0 by linear_combination e01)).resolve_right hs
  have hc : c = 0 :=
    (mul_eq_zero.1 (show c * (a + d) = 0 by linear_combination e10)).resolve_right hs
  subst hb hc
  have ha0 : a ≠ 0 := fun ha => by rw [ha] at e00; simp at e00
  have hd : d = a := sub_eq_zero.1 ((mul_eq_zero.1 (show a * (d - a) = 0 by
    linear_combination hdet - e00)).resolve_left ha0)
  subst hd
  rcases mul_eq_zero.1 (show (d - 1) * (d + 1) = 0 by linear_combination e00) with ha | ha
  · left
    rw [sub_eq_zero.1 ha, Matrix.one_fin_two]
  · right
    rw [eq_neg_of_add_eq_zero_left ha, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem mul_self_eq_one_of_mulVec_eq_self {F : Type} [Field F] [CharP F 2]
    {M : Matrix (Fin 2) (Fin 2) F} (hdet : M.det = 1) {x : Fin 2 → F} (hx : M.mulVec x = x)
    (hx0 : x ≠ 0) : M * M = 1 := by
  rw [Matrix.det_fin_two] at hdet
  have e0 : M 0 0 * x 0 + M 0 1 * x 1 = x 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 0
  have e1 : M 1 0 * x 0 + M 1 1 * x 1 = x 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 1
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hD0 : ((M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0) * x 0 = 0 := by
    linear_combination (M 1 1 - 1) * e0 - M 0 1 * e1
  have hD1 : ((M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0) * x 1 = 0 := by
    linear_combination (M 0 0 - 1) * e1 - M 1 0 * e0
  have hD : (M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0 = 0 := by
    by_contra hne
    apply hx0
    funext i
    fin_cases i
    · exact (mul_eq_zero.mp hD0).resolve_left hne
    · exact (mul_eq_zero.mp hD1).resolve_left hne
  have htr : M 0 0 + M 1 1 = 0 := by linear_combination hdet - hD + h2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination M 0 0 * htr - hdet - h2
  · linear_combination M 0 1 * htr
  · linear_combination M 1 0 * htr
  · linear_combination M 1 1 * htr - hdet - h2

theorem sl2_mul_self_of_fix {K : Type} [Field K] [CharP K 2]
    {A : Matrix (Fin 2) (Fin 2) K} (hdet : A.det = 1) {x : Fin 2 → K} (hx : x ≠ 0)
    (hAx : A.mulVec x = x) : A * A = 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h1 : (A - 1).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨x, hx, by rw [Matrix.sub_mulVec, hAx, Matrix.one_mulVec, sub_self]⟩
  rw [Matrix.det_fin_two] at hdet h1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero] at h1
  have hsum : A 0 0 + A 1 1 = 0 := by linear_combination -h1 + hdet + h2
  have e00 : A 0 0 * A 0 0 + A 0 1 * A 1 0 = 1 := by
    linear_combination -hdet + A 0 0 * hsum - h2
  have e01 : A 0 0 * A 0 1 + A 0 1 * A 1 1 = 0 := by linear_combination A 0 1 * hsum
  have e10 : A 1 0 * A 0 0 + A 1 1 * A 1 0 = 0 := by linear_combination A 1 0 * hsum
  have e11 : A 1 0 * A 0 1 + A 1 1 * A 1 1 = 1 := by
    linear_combination -hdet + A 1 1 * hsum - h2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11]

theorem trace_zero_of_sq {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) (M : Matrix (Fin 2) (Fin 2) R)
    (hM : M * M = -1) (hdet : M.det = 1) : M 0 0 + M 1 1 = 0 := by
  have e00 := congrFun (congrFun hM 0) 0
  have e01 := congrFun (congrFun hM 0) 1
  have e10 := congrFun (congrFun hM 1) 0
  have e11 := congrFun (congrFun hM 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  rw [Matrix.det_fin_two] at hdet
  by_contra ht
  have hb : M 0 1 = 0 := by
    have : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination e01
    exact (mul_eq_zero.mp this).resolve_right ht
  have hc : M 1 0 = 0 := by
    have : M 1 0 * (M 0 0 + M 1 1) = 0 := by linear_combination e10
    exact (mul_eq_zero.mp this).resolve_right ht
  have hsq : (M 0 0 - M 1 1) * (M 0 0 + M 1 1) = 0 := by
    rw [hb, hc] at e00 e11
    linear_combination e00 - e11
  have had : M 0 0 = M 1 1 := by
    have := (mul_eq_zero.mp hsq).resolve_right ht
    linear_combination this
  apply h2
  rw [hb, hc] at e00 hdet
  rw [had] at e00 hdet
  linear_combination e00 - hdet

open Matrix in
theorem transpose_mul_gram_two_mul {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) :
    gᵀ * !![0, 1; -1, 0] * g = g.det • !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two] <;> ring

section

open Matrix
variable {F : Type} [Field F]

theorem sq_fin_two (M : Matrix (Fin 2) (Fin 2) F) :
    M * M = (M 0 0 + M 1 1) • M - M.det • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

end

section

open Matrix
variable {K : Type} [Field K]

theorem det_bdiag (a b c d e f g h : K) :
    (!![a, b, 0, 0; c, d, 0, 0; 0, 0, e, f; 0, 0, g, h] : Matrix (Fin 4) (Fin 4) K).det =
      (a * d - b * c) * (e * h - f * g) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem det_map_two (τ : K ≃+* K) (X : Matrix (Fin 2) (Fin 2) K) :
    (X.map τ).det = τ X.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [map_sub, map_mul]

theorem exists_col {v : Fin 2 → K} (hv : v ≠ 0) :
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det = 1 ∧ M *ᵥ ![1, 0] = v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨!![0, -(v 1)⁻¹; v 1, 0], ?_, ?_⟩
    · simp [Matrix.det_fin_two, h1]
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, h0]
  · refine ⟨!![v 0, 0; v 1, (v 0)⁻¹], ?_, ?_⟩
    · simp [Matrix.det_fin_two, h0]
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct]

end

section

open scoped Matrix
open Matrix
variable {K : Type} [Field K]

theorem det_one_add_vecMulVec (w ψ : Fin 3 → K) :
    (1 + vecMulVec w ψ).det = 1 + ψ ⬝ᵥ w := by
  rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]

end

section

open scoped MatrixGroups
open Matrix
variable {F : Type} [Field F]

theorem det_neg_one_two : (-1 : Matrix (Fin 2) (Fin 2) F).det = 1 := by
  rw [Matrix.det_neg, Matrix.det_one]
  simp

end

section

variable {K : Type} [Field K]

theorem det_of_par {g : Matrix (Fin 3) (Fin 3) K} (h10 : g 1 0 = 0) (h20 : g 2 0 = 0) :
    g.det = g 0 0 * (g 1 1 * g 2 2 - g 1 2 * g 2 1) := by
  rw [Matrix.det_fin_three, h10, h20]
  ring

end

section

universe u

theorem alg_linearIndependent_of_det_ne_zero {K V Γ : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype Γ] [DecidableEq Γ] (h : Γ → V) (α : Γ → Module.Dual K V)
    (hdet : (Matrix.of fun i j => α i (h j)).det ≠ 0) : LinearIndependent K h := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hv : Matrix.mulVec (Matrix.of fun i j => α i (h j)) g = 0 := by
    ext i
    have hi := congrArg (α i) hg
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hi
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← hi]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hv) i

lemma det_one_add_eq_one_of_cube_zero {K : Type*} [Field K] [Finite K] {n : ℕ}
    [Nonempty (Fin n)] (hK : ringChar K ≠ 2) {N : Matrix (Fin n) (Fin n) K} (hN : N ^ 3 = 0) :
    (1 + N).det = 1 := by
  classical
  let ℓ := ringChar K
  have hℓ : ℓ.Prime := CharP.char_is_prime K ℓ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : CharP K ℓ := ringChar.charP K
  have : CharP (Matrix (Fin n) (Fin n) K) ℓ :=
    charP_of_injective_algebraMap (algebraMap K (Matrix (Fin n) (Fin n) K)).injective ℓ
  have hℓ2 : ℓ ≠ 2 := hK
  have hℓ3 : 3 ≤ ℓ := by
    have h2 := hℓ.two_le
    omega
  have hNℓ : N ^ ℓ = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, ℓ = 3 + k := ⟨ℓ - 3, by omega⟩
    rw [hk, pow_add, hN, Matrix.zero_mul]
  have hXℓ : (1 + N) ^ ℓ = 1 := by
    rw [add_pow_char_of_commute ℓ (Commute.one_left N), hNℓ, add_zero, one_pow]
  have hdetpow : (1 + N).det ^ ℓ = 1 := by
    rw [← Matrix.det_pow, hXℓ, Matrix.det_one]
  have hzero : ((1 + N).det - 1) ^ ℓ = 0 := by
    rw [sub_pow_char_of_commute ℓ (Commute.one_right _), hdetpow, one_pow, sub_self]
  have hsub : (1 + N).det - 1 = 0 := (pow_eq_zero_iff (by omega : ℓ ≠ 0)).mp hzero
  exact sub_eq_zero.mp hsub

theorem det_one_add_vecMulVec_eq {m : ℕ} {K : Type} [Field K] (u f : Fin m → K) :
    (1 + Matrix.vecMulVec u f).det = 1 + f ⬝ᵥ u := by
  have h : Matrix.vecMulVec u f = Matrix.replicateCol Unit u * Matrix.replicateRow Unit f := by
    ext a b
    simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow]
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow]

open scoped Pointwise MatrixGroups in
open Matrix in
lemma emb_det (K : Type u) [Field K] (lam a b : K) :
    (!![a, b * lam; b, a] : Matrix (Fin 2) (Fin 2) K).det =
      a ^ 2 - b ^ 2 * lam := by
  simp [Matrix.det_fin_two, pow_two, mul_comm, mul_left_comm]

theorem eq_one_of_mul_mul_eq' {F : Type} [Field F] [CharP F 2] {A B : Matrix (Fin 2) (Fin 2) F}
    (hA : A.det = 1) (h : ∀ X, A * X * B = X) : B = 1 := by
  have hAB : A * B = 1 := by simpa using h 1
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  have hcomm : ∀ X, A * X = X * A := by
    intro X
    calc A * X = A * X * (B * A) := by rw [hBA, Matrix.mul_one]
      _ = A * X * B * A := by simp only [Matrix.mul_assoc]
      _ = X * A := by rw [h X]
  obtain ⟨c, hc⟩ : A ∈ Set.range (Matrix.scalar (Fin 2)) :=
    Matrix.mem_range_scalar_iff_commute_single'.mpr fun i j => (hcomm _).symm
  have hc1 : c = 1 := by
    have hdet : (Matrix.scalar (Fin 2) c).det = c ^ 2 := by
      simp [Matrix.scalar_apply, Matrix.det_diagonal, sq]
    rw [hc, hA] at hdet
    have : c ^ 2 = 1 ^ 2 := by rw [← hdet, one_pow]
    exact CharTwo.sq_inj.mp this
  have hA1 : A = 1 := by rw [← hc, hc1]; simp
  simpa [hA1] using hAB

lemma fepome_fixes_star_of_isometry {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {G M e estar : Matrix ι ι F} (hG : IsUnit G.det) (hMdet : IsUnit M.det)
    (hMiso : Matrix.transpose M * G * M = G)
    (_hMe : M * e = e) (heM : e * M = e)
    (hGest : G * estar = Matrix.transpose e * G) :
    M * estar = estar := by
  have hMtdet : IsUnit (Matrix.transpose M).det := by
    rwa [Matrix.det_transpose]
  have hA : Matrix.transpose M * G * (M * estar) = Matrix.transpose e * G := by
    calc Matrix.transpose M * G * (M * estar)
        = (Matrix.transpose M * G * M) * estar := by rw [← Matrix.mul_assoc]
      _ = G * estar := by rw [hMiso]
      _ = Matrix.transpose e * G := hGest
  have hMinv : (Matrix.transpose M)⁻¹ * Matrix.transpose e = Matrix.transpose e := by
    rw [← Matrix.transpose_nonsing_inv, ← Matrix.transpose_mul]
    congr 1
    have h : (e * M) * M⁻¹ = e := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv M hMdet, Matrix.mul_one]
    rwa [heM] at h
  have hC : G * (M * estar) = G * estar := by
    have h := congrArg (fun X => (Matrix.transpose M)⁻¹ * X) hA
    have hl : (Matrix.transpose M)⁻¹ * (Matrix.transpose M * G * (M * estar))
        = G * (M * estar) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul (Matrix.transpose M) hMtdet, Matrix.one_mul]
    have hr : (Matrix.transpose M)⁻¹ * (Matrix.transpose e * G) = Matrix.transpose e * G := by
      rw [← Matrix.mul_assoc, hMinv]
    rwa [hl, hr, ← hGest] at h
  have hcancel := congrArg (fun X => G⁻¹ * X) hC
  have hL : G⁻¹ * (G * (M * estar)) = M * estar := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.one_mul]
  have hR : G⁻¹ * (G * estar) = estar := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.one_mul]
  rwa [hL, hR] at hcancel

lemma ggQ2xb_det_of_reindex {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Fin n ≃ ι) {C : Matrix ι ι ℤ} {C₀ : Matrix (Fin n) (Fin n) ℤ}
    (h : C = Matrix.reindex e e C₀ ∨ C = (Matrix.reindex e e C₀).transpose) :
    C.det = C₀.det := by
  rcases h with h | h
  · rw [h, Matrix.det_reindex_self e C₀]
  · rw [h, Matrix.det_transpose, Matrix.det_reindex_self e C₀]

theorem isUnit_det_of_mul_self {n : ℕ} {K : Type} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (h : M * M = 1) : IsUnit M.det :=
  isUnit_iff_exists.mpr ⟨M.det, by rw [← Matrix.det_mul, h, Matrix.det_one],
    by rw [← Matrix.det_mul, h, Matrix.det_one]⟩

section

open Matrix
variable {K : Type} [Field K]

theorem det3_of (a b c d e f g h i : K) :
    (!![a, b, c; d, e, f; g, h, i] : Matrix (Fin 3) (Fin 3) K).det =
      a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g := by
  simp [Matrix.det_fin_three]

theorem det_diag_units (α : Kˣ) :
    (!![(α : K), 0; 0, ((α⁻¹ : Kˣ) : K)] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
  rw [det_fin_two_of]
  simp

theorem isUnit_det_unip (t : K) : IsUnit (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) K).det := by
  simp [Matrix.det_fin_two]

end

section

open Matrix
variable {R : Type*} [CommRing R]

theorem det_four (A : Matrix (Fin 4) (Fin 4) R) : A.det =
    A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, Matrix.submatrix]
  ring

end

section

open scoped IsMulCommutative Matrix
variable {F : Type*} [Field F] {n : ℕ}

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type*} [Field K]

theorem det_eq_zero_of_mul_self_eq_zero {N : Matrix (Fin 2) (Fin 2) K} (h : N * N = 0) :
    N.det = 0 := by
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_zero] at this
  exact mul_self_eq_zero.mp this

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K]

theorem det_mul_std (X : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    (X *ᵥ x) 0 * (X *ᵥ y) 1 - (X *ᵥ x) 1 * (X *ᵥ y) 0 = X.det * (x 0 * y 1 - x 1 * y 0) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

end

section

open scoped commutatorElement
open Matrix
variable {K : Type} [Field K]

theorem un5w_det (s : K) : (!![1, s; 0, 1] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
  simp [Matrix.det_fin_two]

end

section

open scoped commutatorElement
open Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

end

end

end CFSG

end

namespace CFSG.GorensteinWalter
universe u
open scoped Pointwise MatrixGroups
open Polynomial

public lemma quad_ne_zero (K : Type u) [Field K] (lam : K) :
    (X ^ 2 - C lam : K[X]) ≠ 0 := by
  intro h
  have hcoeff : (X ^ 2 - C lam).coeff 2 = (0 : K[X]).coeff 2 :=
    congrArg (fun p : K[X] => p.coeff 2) h
  simp at hcoeff

end CFSG.GorensteinWalter
