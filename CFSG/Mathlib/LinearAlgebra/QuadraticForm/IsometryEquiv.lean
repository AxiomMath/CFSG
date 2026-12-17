module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv`

Lemmas about notions from `Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open QuadraticMap in
theorem polar_isometryEquiv {K : Type} [Field K] {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module K V₁] [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V₁}
    {Q₂ : QuadraticForm K V₂} (e : Q₁.IsometryEquiv Q₂) (x y : V₁) :
    polar Q₂ (e x) (e y) = polar Q₁ x y := by
  simp only [polar, ← map_add, e.map_app]

end CFSG
