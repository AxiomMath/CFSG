module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Tactic.Determinant.Bird.Meta`

Lemmas about notions from `Mathlib.Tactic.Determinant.Bird.Meta` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix
variable {K : Type*} [Field K] {n : ℕ}

theorem map_smul_ringAut (σ : K ≃+* K) (a : K) (X : Matrix (Fin n) (Fin n) K) :
    (a • X).map σ = σ a • X.map σ := by
  ext i j
  simp

end

section

open Matrix
variable {K : Type} [Field K]

theorem psu4Twin_eq_zero_of_neg_eq (h2 : (2 : K) ≠ 0) {B : Matrix (Fin 2) (Fin 2) K} (hB : -B = B) :
    B = 0 := by
  have h : (2 : K) • B = 0 := by rw [two_smul]; nth_rw 1 [← hB]; exact neg_add_cancel B
  exact (smul_eq_zero.mp h).resolve_left h2

end

section

open Matrix
variable {K : Type} [Field K] (σ : K ≃+* K)

theorem l3ao_h5_map_smul (c : K) (M : Matrix (Fin 3) (Fin 3) K) :
    (c • M).map σ = σ c • M.map σ := by
  ext i j
  simp

theorem map_map_eq (hσ : ∀ c, σ (σ c) = c) (M : Matrix (Fin 2) (Fin 2) K) :
    (M.map σ).map σ = M := by
  ext i j
  simp [hσ]

end

section

open Matrix
variable {K : Type} [Field K] [Finite K] {p : ℕ} {f : ℕ}

omit [Finite K] in
theorem real_neg (hq : Odd (p ^ f)) {N : Matrix (Fin 4) (Fin 4) K} (hN : N.map (· ^ (p ^ f)) = N) :
    (-N).map (· ^ (p ^ f)) = -N := by
  ext i j
  have := congrFun (congrFun hN i) j
  simp only [Matrix.map_apply, Matrix.neg_apply] at this ⊢
  rw [hq.neg_pow, this]

end

section

open Matrix
variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem map_smul_ringEquiv (σ : k ≃+* k) (a : k) (X : Matrix ι ι k) :
    (a • X).map σ = σ a • X.map σ := by
  ext i j
  simp

end

section

section

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] (fb : K →+* K)

omit [Fintype ι] [DecidableEq ι] in
theorem adj_smul (c : K) (N : Matrix ι ι K) : ((c • N).map fb)ᵀ = fb c • (N.map fb)ᵀ := by
  ext i j; simp

end

end

end CFSG
