module

public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Eigenspace.Basic`

Lemmas about notions from `Mathlib.LinearAlgebra.Eigenspace.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma eigenspace_disjoint_of_ne {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] (D : Module.End K V) {μ ν : K} (h : μ ≠ ν) :
    Disjoint (D.eigenspace μ) (D.eigenspace ν) := by
  refine disjoint_iff_inf_le.mpr ?_
  intro x hx
  rw [Submodule.mem_bot]
  rw [Submodule.mem_inf] at hx
  obtain ⟨hμ, hν⟩ := hx
  rw [Module.End.mem_eigenspace_iff] at hμ hν
  have : (μ - ν) • x = 0 := by rw [sub_smul, ← hμ, ← hν, sub_self]
  rcases smul_eq_zero.mp this with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) h
  · exact h0

open Polynomial in
lemma ker_aeval_X_sub_C {𝕜 W : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W]
    (F : Module.End 𝕜 W) (μ : 𝕜) :
    LinearMap.ker (aeval F (Polynomial.X - Polynomial.C μ)) = F.eigenspace μ := by
  rw [Module.End.eigenspace_def]
  congr 1
  simp [map_sub, aeval_X, Algebra.algebraMap_eq_smul_one]

end CFSG
