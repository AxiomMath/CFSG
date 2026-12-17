module

public import Mathlib.LinearAlgebra.Matrix.Rank
import CFSG.Mathlib.Data.Fintype.Card

public section

namespace CertificateChecks.KernelBM.Fix

open Module
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}

@[expose] noncomputable def kerL (A : Matrix (Fin n) (Fin n) K) : Submodule K (Fin n → K) :=
  LinearMap.ker Aᵀ.mulVecLin

theorem mem_kerL {A : Matrix (Fin n) (Fin n) K} {y : Fin n → K} : y ∈ kerL A ↔ y ᵥ* A = 0 := by
  rw [kerL, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]

theorem finrank_kerL (A : Matrix (Fin n) (Fin n) K) : finrank K (kerL A) + A.rank = n := by
  have h := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  rw [Module.finrank_fin_fun] at h
  rw [kerL, ← Matrix.rank_transpose A, ← Matrix.finrank_range_mulVecLin]
  omega

theorem card_le_kerL {A : Matrix (Fin n) (Fin n) K} {ι : Type*} [Fintype ι] (v : ι → Fin n → K)
    (hv : ∀ i, v i ᵥ* A = 0) (h : LinearIndependent K v) : Fintype.card ι ≤ finrank K (kerL A) := by
  let b : ι → kerL A := fun i => ⟨v i, mem_kerL.2 (hv i)⟩
  have hb : LinearIndependent K ((kerL A).subtype ∘ b) := h
  exact (LinearIndependent.of_comp _ hb).fintype_card_le_finrank

theorem mem_span_of_finrank_le_one {S : Submodule K (Fin n → K)} (h : finrank K S ≤ 1)
    {f y : Fin n → K} (hf : f ∈ S) (hy : y ∈ S) (hf0 : f ≠ 0) : ∃ c : K, c • f = y := by
  have hspan : Submodule.span K {f} = S :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.singleton_subset_iff.2 hf))
      (h.trans (finrank_span_singleton hf0).ge)
  rw [← hspan] at hy
  exact Submodule.mem_span_singleton.1 hy

end CertificateChecks.KernelBM.Fix

end
