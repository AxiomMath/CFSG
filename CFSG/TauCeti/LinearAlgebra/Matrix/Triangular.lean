module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Supplementary lemmas for `TauCeti.LinearAlgebra.Matrix.Triangular`

Lemmas about notions from `TauCeti.LinearAlgebra.Matrix.Triangular` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Module Submodule
variable {K : Type} [Field K]

theorem sub_one_mem_flag {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Basis (Fin n) K V) {T : V →ₗ[K] V}
    (hT : (LinearMap.toMatrixAlgEquiv b T).IsUpperUnitriangular) (i : ℕ) {v : V}
    (hv : v ∈ span K (b '' {j | (j : ℕ) < i + 1})) :
    (T - 1) v ∈ span K (b '' {j | (j : ℕ) < i}) := by
  obtain ⟨hTu, hTd⟩ := (Matrix.isUpperUnitriangular_def _).mp hT
  have hle : span K (b '' {j | (j : ℕ) < i + 1}) ≤
      (span K (b '' {j | (j : ℕ) < i})).comap (T - 1) := by
    rw [span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, mem_comap, Basis.mem_span_image]
    intro k hk
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hk
    simp only [Set.mem_ofPred_eq] at hj ⊢
    by_contra hki
    apply hk
    have hjk : j ≤ k := by
      rw [Fin.le_iff_val_le_val]
      omega
    rcases hjk.lt_or_eq with hlt | heq
    · have h0 : LinearMap.toMatrixAlgEquiv b T k j = 0 := hTu (show id j < id k from hlt)
      rw [LinearMap.toMatrixAlgEquiv_apply] at h0
      rw [LinearMap.sub_apply, map_sub, sub_apply, h0, one_apply_eq_self,
        Basis.repr_self, Finsupp.single_apply, ite_eq_right hlt.ne', sub_zero]
    · subst heq
      have h1 : LinearMap.toMatrixAlgEquiv b T j j = 1 := hTd j
      rw [LinearMap.toMatrixAlgEquiv_apply] at h1
      rw [LinearMap.sub_apply, map_sub, sub_apply, h1, one_apply_eq_self,
        Basis.repr_self, Finsupp.single_eq_same, sub_self]
  exact hle hv

end

end CFSG
