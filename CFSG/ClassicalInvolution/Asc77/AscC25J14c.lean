module

public import CFSG.ClassicalInvolution.Asc77.AscC25J14b
public import CFSG.ClassicalInvolution.Asc77.AscR10QV
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

set_option linter.unusedSectionVars false

namespace CFSG.ClassicalInvolution.Asc77.C25J

open CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Disconnected CFSG.ClassicalInvolution.Disconnected.AschTight
  CFSG.ClassicalInvolution.Disconnected.AschTight.S1911
  CFSG.RankThreeCoreUniqueness CFSG.RankThreeCoreUniqueness.Helpers
  CFSG.ClassicalInvolution.Asc77.C25V CFSG.ClassicalInvolution.Asc77.C25H
  CFSG.ClassicalInvolution.Asc77.C25X CFSG.ClassicalInvolution.Asc77.T3CII
  CFSG.ClassicalInvolution.Asc77.C25I CFSG.ClassicalInvolution.Uniform
open CFSG.ClassicalInvolution.Asc77.T3
open scoped MatrixGroups commutatorElement

section Restrict

variable {H : Type} [Group H] [Finite H] {Λ : Set (Subgroup H)}


end Restrict

section Sec

variable {Y₀ : Type} [Group Y₀] [Finite Y₀]


theorem aEmpty_secFamily {L : Subgroup Y₀} (hΛ : HypOmegaModU (.sl2 3 1) (conjFamily L))
    (hA : ∀ M ∈ conjFamily L, AEmpty (conjFamily L) M) :
    ∀ M ∈ oddQuotientFamily (restrictFamily (conjFamily L) (conjGen L)),
      AEmpty (oddQuotientFamily (restrictFamily (conjFamily L) (conjGen L))) M := by
  set X := conjGen L with hX
  have hΩg : HypOmegaGen (conjFamily L) := hypOmegaGenU_of_modU (MemberType.cert_sl2 3 1) hΛ
  have hN₀odd : Odd (Nat.card (classicalInvolutionOddCore ↥X)) :=
    CFSG.ComponentClassification.OddCore.odd_card ↥X
  have hΛ₁ : HypOmegaModU (.sl2 3 1) (restrictFamily (conjFamily L) X) :=
    hypOmegaModU_restrict hΛ X
  have hΛ₁g : HypOmegaGen (restrictFamily (conjFamily L) X) :=
    hypOmegaGenU_of_modU (MemberType.cert_sl2 3 1) hΛ₁
  have hΛ' : HypOmegaGen
      (quotFamily (restrictFamily (conjFamily L) X) (classicalInvolutionOddCore ↥X)) :=
    hypOmegaGenU_of_modU (MemberType.cert_sl2 3 1) (hypOmegaModU_oddQuotientFamily hΛ₁)
  have hΛA : ∀ M ∈ restrictFamily (conjFamily L) X,
      AEmpty (restrictFamily (conjFamily L) X) M := by
    rintro _ ⟨M, hM, hMY, rfl⟩
    exact aEmpty_restrict_gen hΩg hMY (hA M hM)
  exact aEmpty_quotFamily_gen hΛ₁g hΛ' hN₀odd hΛA

end Sec

end CFSG.ClassicalInvolution.Asc77.C25J
