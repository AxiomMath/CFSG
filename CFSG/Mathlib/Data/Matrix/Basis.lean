module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.LinearCombination
public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Data.Matrix.Basis`

Lemmas about notions from `Mathlib.Data.Matrix.Basis` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Matrix in
theorem vecMulVec_single (i j : Fin 24) :
    vecMulVec (Pi.single i (1 : ℚ)) (Pi.single j 1) = Matrix.single i j 1 := by
  ext k l
  simp only [vecMulVec_apply, Pi.single_apply, Matrix.single_apply]
  split_ifs <;> simp_all

section

open Matrix
variable {F : Type*} [Field F] {n : ℕ}

theorem diagonal_mul_single' (t : Fin n → F) (i j : Fin n) (c : F) :
    diagonal t * single i j c = single i j (t i * c) := by
  ext a b
  rw [diagonal_mul, single_apply, single_apply]
  split_ifs with h
  · rw [h.1]
  · rw [mul_zero]

theorem single_comm_diag (d : Fin n → F) (i j : Fin n) (c : F) (h : d i = d j) :
    Matrix.single i j c * Matrix.diagonal d = Matrix.diagonal d * Matrix.single i j c := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hab : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := hab
    simp [h, mul_comm]
  · simp [hab]

theorem single_mul_diagonal' (t : Fin n → F) (i j : Fin n) (c : F) :
    single i j c * diagonal t = single i j (c * t j) := by
  ext a b
  rw [mul_diagonal, single_apply, single_apply]
  split_ifs with h
  · rw [h.2]
  · rw [zero_mul]

end

section

open Matrix
variable {F : Type} [Field F] {n : ℕ}

theorem mul_single_mul_apply (M N : Matrix (Fin n) (Fin n) F) (i j : Fin n) (c : F) (a b : Fin n) :
    (M * Matrix.single i j c * N) a b = M a i * c * N j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same c i j a M]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne c i j a k hk M, zero_mul]
  · simp

end

section

open Matrix
variable {K : Type} [Field K]

theorem mul_single_mul_apply' {n : Type} [Fintype n] [DecidableEq n] (P Q : Matrix n n K)
    (r c : n) (s : K) (i j : n) :
    (P * Matrix.single r c s * Q) i j = P i r * s * Q c j := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single c]
  · simp [mul_assoc]
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

end

section

open Matrix
variable {K : Type} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem map_one_add_single {n : ℕ} (σ : K ≃+* K) (a b : Fin n) (c : K) :
    ((1 : Matrix (Fin n) (Fin n) K) + single a b c).map σ = 1 + single a b (σ c) := by
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.one_apply, single_apply]
  split_ifs <;> simp_all

end

section

open scoped commutatorElement
open Matrix
variable {n : ℕ} {F : Type*} [Field F]

theorem entries_of_comm_single {M : Matrix (Fin n) (Fin n) F} {i j : Fin n}
    (h : M * single i j (1 : F) = single i j 1 * M) :
    (∀ k, k ≠ i → M k i = 0) ∧ (∀ l, l ≠ j → M j l = 0) ∧ M i i = M j j := by
  refine ⟨fun k hk => ?_, fun l hl => ?_, ?_⟩
  · have h1 := congrFun (congrFun h k) j
    rw [mul_single_apply_same, single_mul_apply_of_ne (h := hk), mul_one] at h1
    exact h1
  · have h1 := congrFun (congrFun h i) l
    rw [mul_single_apply_of_ne (hbj := hl), single_mul_apply_same, one_mul] at h1
    exact h1.symm
  · have h1 := congrFun (congrFun h i) j
    rw [mul_single_apply_same, single_mul_apply_same, mul_one, one_mul] at h1
    exact h1

end

section

open scoped commutatorElement Pointwise
open Matrix
variable {K : Type} [Field K]

theorem a2_map_single {L : Type} [Field L] (σ : K →+* L) (p q : Fin 3) (c : K) :
    (single p q c : Matrix (Fin 3) (Fin 3) K).map σ = single p q (σ c) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp

theorem diagonal_conj_one_add_single {d d' : Fin 3 → K} (hd : ∀ k, d k * d' k = 1)
    (p q : Fin 3) (c : K) :
    diagonal d * (1 + single p q c) * diagonal d' = 1 + single p q (d p * c * d' q) := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    by_cases h : p = a ∧ q = a
    · obtain ⟨hp, hq⟩ := h
      simp only [hp, hq, and_self, ite_true]
      linear_combination hd a
    · simp only [ite_true, h, ite_false, add_zero, mul_one]
      exact hd a
  · by_cases h : p = a ∧ q = b
    · obtain ⟨hp, hq⟩ := h
      simp only [hp, hq, hab, and_self, ite_true, ite_false, zero_add]
    · simp only [hab, h, ite_false, add_zero, mul_zero, zero_mul]

end

section

theorem diag_comm_one_add_single {K : Type} [Field K] {n : ℕ} (t : Fin n → K)
    {i j : Fin n} (h : t i = t j) :
    Matrix.diagonal t * (1 + Matrix.single i j (1 : K)) =
      (1 + Matrix.single i j (1 : K)) * Matrix.diagonal t := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  ext a c
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
  split_ifs with hac
  · obtain ⟨rfl, rfl⟩ := hac
    rw [h, mul_one, one_mul]
  · simp

section

open scoped commutatorElement
open Matrix
variable {K : Type*} [Field K] {r : ℕ}

theorem sum_single_diag_apply (B : Matrix (Fin r) (Fin r) K) (x y : Fin r) :
    (∑ k, single k k (B k k)) x y = if x = y then B x x else 0 := by
  simp only [Matrix.sum_apply, single_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => h (hk.1.symm.trans hk.2)

end

end

end CFSG
