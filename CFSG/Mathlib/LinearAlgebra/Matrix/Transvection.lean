module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.Transvection`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.Transvection` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem transvection_mulVec' {F : Type} [Field F] (i j : Fin 3) (c : F) (x : Fin 3 → F) :
    (Matrix.transvection i j c).mulVec x = x + Pi.single i (c * x j) := by
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq]
  congr 1
  ext r
  simp [Pi.single_apply]

section

open Matrix
variable {k : Type} [Field k] {r : ℕ}

theorem transvection_inl_inr (i : Fin r) (c : k) :
    transvection (Sum.inl i : Fin r ⊕ Fin r) (Sum.inr i) c =
      fromBlocks 1 (single i i c) 0 1 := by
  ext (a | a) (b | b) <;>
    simp [transvection, Matrix.one_apply, Matrix.single_apply, fromBlocks]

end

section

open scoped commutatorElement
open Matrix
variable {K : Type} [Field K]

theorem diag_conj_transvection (v : Fin 3 → K) (hv : ∀ i, v i ≠ 0) (a b : Fin 3) (t : K) :
    diagonal v * transvection a b t * diagonal (fun i => (v i)⁻¹) =
      transvection a b (v a * t * (v b)⁻¹) := by
  ext i j
  rw [mul_diagonal, diagonal_mul, transvection, transvection, Matrix.add_apply, Matrix.add_apply,
    mul_add, add_mul]
  congr 1
  · by_cases hij : i = j
    · subst hij
      rw [one_apply_eq, mul_one, mul_inv_cancel₀ (hv i)]
    · rw [one_apply_ne hij, mul_zero, zero_mul]
  · rw [single_apply, single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rfl
    · rw [mul_zero, zero_mul]

end

section

open scoped commutatorElement
variable {F : Type} [Field F]

theorem transvection_mulVec_sub {i j : Fin 3} (c : F) (u : Fin 3 → F) :
    (Matrix.transvection i j c).mulVec u - u = Pi.single i (c * u j) := by
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left,
    Matrix.single_mulVec]
  funext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

end

section

open scoped commutatorElement Matrix in
theorem n6_transpose_transvection {d : ℕ} {K : Type} [Field K] (i j : Fin d) (c : K) :
    (Matrix.transvection i j c)ᵀ = Matrix.transvection j i c := by
  simp [Matrix.transvection, Matrix.transpose_add]

open Matrix in
theorem nat_transvection_mulVec {E : Type*} [Field E] {s : ℕ} (i j : Fin s) (t : E)
    (v : Fin s → E) : transvection i j t *ᵥ v = v + Pi.single i (t * v j) := by
  rw [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  rfl

open Matrix in
theorem nat_transvection_transpose {K : Type*} [Field K] {n : ℕ} (a b : Fin n) (c : K) :
    (Matrix.transvection a b c)ᵀ = Matrix.transvection b a c := by
  simp only [Matrix.transvection, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_single]

section

open Matrix
variable {F : Type} [Field F]

theorem burnsideAut_transvection_one_zero (c : F) :
    Matrix.transvection (1 : Fin 2) 0 c = !![1, 0; c, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transvection]

theorem burnsideAut_transvection_zero_one (c : F) :
    Matrix.transvection (0 : Fin 2) 1 c = !![1, c; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transvection]

end

section

open Matrix
variable {K : Type} [Field K] {n : ℕ}

theorem transvection_transpose_eq_transvection (i j : Fin n) (c : K) :
    (transvection i j c)ᵀ = transvection j i c := by
  rw [transvection, transvection, transpose_add, transpose_one, transpose_single]

end

end

end CFSG
