module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.Defs`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem mat_two_eq {α : Type*} {X Y : Matrix (Fin 2) (Fin 2) α} (h00 : X 0 0 = Y 0 0)
    (h01 : X 0 1 = Y 0 1) (h10 : X 1 0 = Y 1 0) (h11 : X 1 1 = Y 1 1) : X = Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

section

open Matrix
variable {K : Type} [Field K]

omit [Field K] in
theorem binary_ext {A B : Matrix (Fin 2) (Fin 2) K} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  rw [eta_fin_two A, eta_fin_two B, h00, h01, h10, h11]

end

section

theorem ggLK_leaf_transport {ι : Type} {C : Matrix ι ι ℤ} {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℤ} (e : Fin n ≃ ι) (he : ∀ i j, C (e i) (e j) = T i j) {a : ι}
    (ha : ∃! c, c ≠ a ∧ C a c ≠ 0) : ∃! c, c ≠ e.symm a ∧ T (e.symm a) c ≠ 0 := by
  obtain ⟨c, ⟨hca, hCac⟩, huniq⟩ := ha
  refine ⟨e.symm c, ⟨fun h => hca (e.symm.injective h), ?_⟩, fun d ⟨hd, hTd⟩ => ?_⟩
  · rw [← he, e.apply_symm_apply, e.apply_symm_apply]
    exact hCac
  · have h1 : e d = c := huniq (e d) ⟨fun h => hd (by rw [← h, e.symm_apply_apply]), by
      rw [← e.apply_symm_apply a, he]
      exact hTd⟩
    rw [← h1, e.symm_apply_apply]

lemma ggQ2xKDd_leaf_of_row {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ)
    (a₀ : Fin n)
    (hprev : ∀ {i j : Fin n}, j.val + 1 = i.val → M i j ≠ 0)
    (hnext : ∀ {i j : Fin n}, i.val + 1 = j.val → M i j ≠ 0)
    (h : ∃! c, c ≠ a₀ ∧ M a₀ c ≠ 0) : a₀.val = 0 ∨ a₀.val = n - 1 := by
  rcases Nat.eq_zero_or_pos a₀.val with h0 | hpos
  · exact Or.inl h0
  · by_cases hlast : a₀.val = n - 1
    · exact Or.inr hlast
    · exfalso
      obtain ⟨c, _, huniq⟩ := h
      have hlt : a₀.val < n - 1 := by have := a₀.isLt; omega
      have hM1 : M a₀ ⟨a₀.val - 1, by omega⟩ ≠ 0 :=
        hprev (i := a₀) (j := ⟨a₀.val - 1, by omega⟩) (by simp only; omega)
      have hM2 : M a₀ ⟨a₀.val + 1, by omega⟩ ≠ 0 :=
        hnext (i := a₀) (j := ⟨a₀.val + 1, by omega⟩) (by simp only)
      have hne1 : (⟨a₀.val - 1, by omega⟩ : Fin n) ≠ a₀ := by
        intro h'; have := congrArg Fin.val h'; simp at this; omega
      have hne2 : (⟨a₀.val + 1, by omega⟩ : Fin n) ≠ a₀ := by
        intro h'
        have h2 : a₀.val + 1 = a₀.val := congrArg Fin.val h'
        omega
      have hu1 := huniq _ ⟨hne1, hM1⟩
      have hu2 := huniq _ ⟨hne2, hM2⟩
      have hEq : (⟨a₀.val - 1, by omega⟩ : Fin n) = ⟨a₀.val + 1, by omega⟩ :=
        hu1.trans hu2.symm
      have h2 : a₀.val - 1 = a₀.val + 1 := by
        simpa using congrArg Fin.val hEq
      omega

theorem models_of_reindex {n : ℕ} {Λ : Type} {C₀ : Matrix (Fin n) (Fin n) ℤ}
    (e : Fin n ≃ Λ) {C : Matrix Λ Λ ℤ}
    (h : C = Matrix.reindex e e C₀ ∨ C = (Matrix.reindex e e C₀).transpose) :
    (∀ i j, C (e i) (e j) = C₀ i j) ∨ (∀ i j, C (e i) (e j) = C₀ j i) := by
  rcases h with h | h
  · left
    intro i j
    simp only [h, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  · right
    intro i j
    simp only [h, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]

end

end CFSG
