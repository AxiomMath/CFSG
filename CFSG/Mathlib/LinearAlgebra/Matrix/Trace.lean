module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Mathlib.Tactic.LinearCombination

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.Trace`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.Trace` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem trace_mapMatrix {K : Type} [Field K] (τ : K ≃+* K) (M : Matrix (Fin 3) (Fin 3) K) :
    (τ.mapMatrix M).trace = τ M.trace := by
  simp [RingEquiv.mapMatrix_apply, Matrix.trace]

theorem trace_map_two {K : Type} [Field K] (τ : K ≃+* K)
    (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix.trace (M.map τ) = τ (Matrix.trace M) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]

section

open Matrix
variable {F : Type} [Field F]

theorem trace_fromBlocks_two (a b c d : Matrix (Fin 2) (Fin 2) F) :
    (fromBlocks a b c d).trace = a.trace + d.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

end

section

open Matrix
variable {K : Type} [Field K]

theorem trace_map_ringEquiv {n : Type*} [Fintype n] (σ : K ≃+* K) (M : Matrix n n K) :
    (M.map σ).trace = σ M.trace := by
  simp [Matrix.trace, map_sum]

end

section

section

open Matrix
variable {K : Type} [Field K]

theorem mul_add_mul_eq_trace_smul {X Y : Matrix (Fin 2) (Fin 2) K} (hX : X.trace = 0)
    (hY : Y.trace = 0) : X * Y + Y * X = (X * Y).trace • 1 := by
  rw [trace_fin_two] at hX hY
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, trace_fin_two, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero]
  · linear_combination Y 0 0 * hX - X 1 1 * hY
  · linear_combination Y 0 1 * hX + X 0 1 * hY
  · linear_combination Y 1 0 * hX + X 1 0 * hY
  · linear_combination X 1 1 * hY - Y 0 0 * hX

theorem trace_siegel (S : Matrix (Fin 2) (Fin 2) K) :
    (fromBlocks 1 S 0 1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K).trace = 4 := by
  simp [Matrix.trace, Fintype.sum_sum_type]
  norm_num

end

end

end CFSG
