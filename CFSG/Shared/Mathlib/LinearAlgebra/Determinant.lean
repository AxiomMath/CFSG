module

public import Mathlib.LinearAlgebra.Determinant

namespace CFSG.LinearAlgebra.RootGroupSL
variable {k : Type} [Field k]

public lemma det_prodCongr {A B : Type} [AddCommGroup A] [Module k A] [Module.Finite k A]
    [AddCommGroup B] [Module k B] [Module.Finite k B]
    (e₁ : A ≃ₗ[k] A) (e₂ : B ≃ₗ[k] B) :
    LinearEquiv.det (e₁.prodCongr e₂) = LinearEquiv.det e₁ * LinearEquiv.det e₂ := by
  apply Units.ext
  simp only [LinearEquiv.coe_det, LinearEquiv.coe_prodCongr, Units.val_mul,
    LinearMap.det_prodMap]

end CFSG.LinearAlgebra.RootGroupSL
