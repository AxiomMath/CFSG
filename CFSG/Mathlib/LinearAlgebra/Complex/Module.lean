module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Init.Core
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Complex.Module`

Lemmas about notions from `Mathlib.LinearAlgebra.Complex.Module` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_gaussian_of_mem_adjoin {i : ℂ} (hi : i ^ 2 = -1) {t : ℂ}
    (ht : t ∈ Algebra.adjoin ℤ ({i} : Set ℂ)) : ∃ s k : ℤ, t = s + k * i := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, by rw [hx]; push_cast; ring⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, k, rfl⟩ := hx
    obtain ⟨s', k', rfl⟩ := hy
    exact ⟨s + s', k + k', by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, k, rfl⟩ := hx
    obtain ⟨s', k', rfl⟩ := hy
    exact ⟨s * s' - k * k', s * k' + k * s', by push_cast; linear_combination (k * k' : ℂ) * hi⟩

section

lemma matrix_stdBasis_repr_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (i j : ι) :
    (Matrix.stdBasis ℂ ι ι).repr M (i, j) = M i j := by
  simp [Matrix.stdBasis]

end

end CFSG
