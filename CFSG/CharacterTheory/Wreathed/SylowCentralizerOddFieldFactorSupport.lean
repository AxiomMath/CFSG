module

public import CFSG.CharacterTheory.Semidihedral.OddFieldLift

public section

namespace CFSG.Wreathed.SylowCentralizerOddField

universe u v

open CFSG.Semidihedral.OddFieldLift CFSG.Semidihedral.SemilinearOddExtensions

@[expose] noncomputable def fieldProjection (F : Type u) [Field F] [Finite F]
    (Sigma : Subgroup (F ≃+* F)) : Gamma F Sigma →* Sigma :=
  (gammaFieldEquiv F Sigma).toMonoidHom.comp
    (SemidirectProduct.rightHom.comp (gammaSemidirectEquiv F Sigma).symm.toMonoidHom)

theorem fieldProjection_mul (F : Type u) [Field F] [Finite F] (Sigma : Subgroup (F ≃+* F))
    (g : Gamma F Sigma) (hg : g ∈ gammaLinear F Sigma) (sigma : Sigma) :
    fieldProjection F Sigma (g * ((gammaFieldEquiv F Sigma).symm sigma : Gamma F Sigma)) =
      sigma := by
  have h : (gammaSemidirectEquiv F Sigma) (SemidirectProduct.mk ⟨g, hg⟩
      ((gammaFieldEquiv F Sigma).symm sigma)) =
        g * ((gammaFieldEquiv F Sigma).symm sigma : Gamma F Sigma) :=
    internalSemidirectEquiv_apply _ _ _ _
  simp only [fieldProjection, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← h, MulEquiv.symm_apply_apply, SemidirectProduct.rightHom_eq_right,
    MulEquiv.apply_symm_apply]

end CFSG.Wreathed.SylowCentralizerOddField
