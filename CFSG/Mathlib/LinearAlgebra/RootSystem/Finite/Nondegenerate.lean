module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate`

Lemmas about notions from `Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Polynomial Module Multiplicative
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

theorem isCompl_polarOrth [FiniteDimensional K V] {W : Submodule K V}
    (hW : ∀ w ∈ W, (∀ v ∈ W, QuadraticMap.polar Q v w = 0) → w = 0) :
    IsCompl W (LinearMap.BilinForm.orthogonal (QuadraticMap.polarBilin Q) W) := by
  refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y hxy => ?_).mpr ?_
  · rw [QuadraticMap.polarBilin_apply_apply] at hxy ⊢
    rw [QuadraticMap.polar_comm]
    exact hxy
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    exact hW w hw fun v hv => LinearMap.BilinForm.mem_orthogonal_iff.mp hw' v hv

end

section

open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

theorem mem_orth_iff {W : Submodule K V} {z : V} :
    z ∈ LinearMap.BilinForm.orthogonal (polarBilin Q) W ↔ ∀ x ∈ W, polar Q x z = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  exact Iff.rfl

end

end CFSG
