module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Init.ByCases
public import Init.Core
public import Init.Data.Option.Instances
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.Permutation`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.Permutation` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Equiv
variable {F : Type} [Field F]

theorem permMatrix_apply {m : ℕ} (σ : Perm (Fin m)) (i j : Fin m) :
    σ.permMatrix F i j = if σ i = j then 1 else 0 := by
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

end

section

open Matrix
variable {K : Type} [Field K] {n : ℕ}

theorem permMatrix_swap_apply (i j a b : Fin n) :
    (Equiv.swap i j).permMatrix K a b = if Equiv.swap i j a = b then 1 else 0 := by
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

end

section

lemma qtwoDB12_permMatrix_apply {K : Type} [Field K] {n : ℕ} (τ : Equiv.Perm (Fin n))
    (i j : Fin n) : (τ.permMatrix K) i j = if j = τ i then 1 else 0 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  by_cases h : j = τ i
  · simp [h]
  · have h' : τ i ≠ j := fun hh => h hh.symm
    simp [h, h']

theorem uniPermMatrix_apply' {d : ℕ} {F : Type} [Field F] (σ : Equiv.Perm (Fin d))
    (i j : Fin d) : σ.permMatrix F i j = if σ i = j then 1 else 0 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]

section

open Matrix
variable {K : Type} [Field K]

theorem l4_permMatrix_apply (σ : Equiv.Perm (Fin 4)) (r c : Fin 4) :
    σ.permMatrix K r c = if σ r = c then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

end

section

open Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
theorem permMatrix_symm_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ₁ τ₂ : Equiv.Perm ι) :
    Equiv.Perm.permMatrix K τ₁.symm * Equiv.Perm.permMatrix K τ₂.symm =
      Equiv.Perm.permMatrix K (τ₁ * τ₂).symm := by
  rw [← Matrix.permMatrix_mul (σ := τ₂.symm) (τ := τ₁.symm)]
  congr 1

end

end

end CFSG

end

namespace CFSG.LocalAnalysis.GLTheoremA.T173A

public theorem diagonal_comm_permMatrix_swap {d : ℕ} {F : Type} [Field F] {b b' : Fin d}
    {h : Fin d → F} (hh : h b = h b') :
    Matrix.diagonal h * (Equiv.swap b b').permMatrix F =
      (Equiv.swap b b').permMatrix F * Matrix.diagonal h := by
  have hswap : ∀ i, h (Equiv.swap b b' i) = h i := by
    intro i
    by_cases hib : i = b
    · subst hib; rw [Equiv.swap_apply_left, hh]
    · by_cases hib' : i = b'
      · subst hib'; rw [Equiv.swap_apply_right, hh]
      · rw [Equiv.swap_apply_of_ne_of_ne hib hib']
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, uniPermMatrix_apply']
  by_cases hij : Equiv.swap b b' i = j
  · rw [ite_eq_left hij, mul_one, one_mul]
    rw [← hij, hswap i]
  · rw [ite_eq_right hij, mul_zero, zero_mul]

end CFSG.LocalAnalysis.GLTheoremA.T173A

namespace CFSG.LocalAnalysis.GLTheoremA.T173A

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.T173A.uniPermMatrix_map_pow {n d : ℕ} {F : Type} [Field F] (σ : Equiv.Perm (Fin d))
    (hq0 : 2 ^ n ≠ 0) : (σ.permMatrix F).map (· ^ (2 ^ n)) = σ.permMatrix F := by
  ext i j
  rw [Matrix.map_apply, uniPermMatrix_apply']
  by_cases h : σ i = j
  · simp [h]
  · rw [ite_eq_right h]
    exact zero_pow hq0

end CFSG.LocalAnalysis.GLTheoremA.T173A

namespace CFSG.RankThree.PartTwo.Sec4.RonanK432.L4Diag
open Matrix
variable {K : Type} [Field K]

public theorem permMatrix_mul_diagonal (σ : Equiv.Perm (Fin 4)) (d : Fin 4 → K) :
    σ.permMatrix K * diagonal d = diagonal (fun r => d (σ r)) * σ.permMatrix K := by
  ext r c
  rw [mul_diagonal, diagonal_mul]
  simp only [l4_permMatrix_apply]
  split_ifs with h
  · rw [h, one_mul, mul_one]
  · rw [zero_mul, mul_zero]

end CFSG.RankThree.PartTwo.Sec4.RonanK432.L4Diag
