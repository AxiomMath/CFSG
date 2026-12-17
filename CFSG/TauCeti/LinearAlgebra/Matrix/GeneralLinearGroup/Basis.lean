module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# Supplementary lemmas for `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis`

Lemmas about notions from `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped commutatorElement Matrix in
theorem toGL_mulVec_equivFun {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K W) (f : W ≃ₗ[K] W) (w : W) :
    (b.toGL f : Matrix ι ι K) *ᵥ b.equivFun w = b.equivFun (f w) := by
  have h1 : (Matrix.GeneralLinearGroup.toLin' b (b.toGL f)).toLinearEquiv w = f w := by
    rw [Module.Basis.toLin'_toGL]
    rfl
  rw [Matrix.GeneralLinearGroup.toLin'_apply] at h1
  apply b.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply, ← h1,
    Fintype.linearCombination_apply]
  rfl

end CFSG
