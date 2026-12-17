module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.LinearCombination
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.RingTheory.SimpleRing.Principal
public import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Supplementary lemmas for `Mathlib.CategoryTheory.Preadditive.Mat`

Lemmas about notions from `Mathlib.CategoryTheory.Preadditive.Mat` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem diag_pow {K : Type} [Field K] (a b : K) (k : ℕ) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) K) ^ k = !![a ^ k, 0; 0, b ^ k] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih => rw [pow_succ, ih, Matrix.mul_fin_two]; simp [pow_succ]

theorem scalar_of_commute_two {F : Type} [Field F] (M : Matrix (Fin 2) (Fin 2) F)
    (hu : M * !![1, 1; 0, 1] = !![1, 1; 0, 1] * M) (hv : M * !![1, 0; 1, 1] = !![1, 0; 1, 1] * M) :
    ∃ μ : F, M = μ • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [Matrix.eta_fin_two M] at hu hv
  simp only [Matrix.mul_fin_two] at hu hv
  have a1 := congrFun (congrFun hu 0) 0
  have a2 := congrFun (congrFun hu 0) 1
  have a3 := congrFun (congrFun hv 0) 0
  simp at a1 a2 a3
  have c11 : M 1 1 = M 0 0 := by linear_combination -a2
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a1, a3, c11]

section

open Matrix
variable {F : Type} [Field F]

theorem diag4_eq (a b c d : F) :
    (!![a, 0, 0, 0; 0, b, 0, 0; 0, 0, c, 0; 0, 0, 0, d] : Matrix (Fin 4) (Fin 4) F) =
      Matrix.diagonal ![a, b, c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem eq_smul_one_of_comm {M : Matrix (Fin 2) (Fin 2) F}
    (hu : M * !![1, 1; 0, 1] = !![1, 1; 0, 1] * M) (hl : M * !![1, 0; 1, 1] = !![1, 0; 1, 1] * M) :
    M = M 0 0 • 1 := by
  have u10 : M 1 0 = 0 := by
    have := congrFun (congrFun hu 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    exact this
  have u11 : M 1 1 = M 0 0 := by
    have := congrFun (congrFun hu 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination -this
  have l01 : M 0 1 = 0 := by
    have := congrFun (congrFun hl 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    exact this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u10, u11, l01]

end

section

open Matrix
variable {K : Type} [Field K]

theorem swap2_mul_self : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) * !![0, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem vecMul_e2 (B : Matrix (Fin 3) (Fin 3) K) (j : Fin 3) :
    (![0, 0, 1] ᵥ* B) j = B 2 j := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]

end

section

universe u

open scoped Pointwise in
open Matrix in
lemma emb_diag_conj (K : Type u) [Field K] (lam a b : K) :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) K) *
      !![a, b * lam; b, a] * !![1, 0; 0, -1] =
    !![a, -(b * lam); -b, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

open scoped Pointwise in
open Matrix in
lemma emb_mul (K : Type u) [Field K] (lam a b c d : K) :
    (!![a, b * lam; b, a] : Matrix (Fin 2) (Fin 2) K) *
      !![c, d * lam; d, c] =
    !![a * c + b * d * lam, (a * d + b * c) * lam;
      a * d + b * c, a * c + b * d * lam] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem pattern_of_commute {F : Type} [Field F] {g : Matrix (Fin 4) (Fin 4) F} {ω : F} (hω : ω ≠ 1)
    (h : g * Matrix.diagonal ![ω, ω, ω, 1] = Matrix.diagonal ![ω, ω, ω, 1] * g) :
    g 0 3 = 0 ∧ g 1 3 = 0 ∧ g 2 3 = 0 ∧ g 3 0 = 0 ∧ g 3 1 = 0 ∧ g 3 2 = 0 := by
  have hc : Commute (Matrix.diagonal ![ω, ω, ω, 1]) g := h.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact TauCeti.apply_eq_zero_of_commute_diagonal hc (by simpa using hω)
  · exact TauCeti.apply_eq_zero_of_commute_diagonal hc (by simpa using hω)
  · exact TauCeti.apply_eq_zero_of_commute_diagonal hc (by simpa using hω)
  · exact TauCeti.apply_eq_zero_of_commute_diagonal hc (by simpa using hω.symm)
  · exact TauCeti.apply_eq_zero_of_commute_diagonal hc (by simpa using hω.symm)
  · exact TauCeti.apply_eq_zero_of_commute_diagonal hc (by simpa using hω.symm)

section

open scoped Matrix
variable {F : Type} [Field F] [Finite F]

end

end

end CFSG
