module

public import CFSG.ClassicalInvolution.Asc77.AscIH8Bridge
public import CFSG.ClassicalInvolution.Asc77.WP2Defs
public import CFSG.ClassicalInvolution.Generic.Frame
public import CFSG.LinearAlgebra.SL2MinimalFaithfulMatrix
public import CFSG.ClassicalInvolution.Asc77.Lemma310
public import CFSG.ClassicalInvolution.Asc77.ThmEStatement
public import CFSG.ClassicalInvolution.Asc77.WP1Section6
public import CFSG.ClassicalInvolution.Asc77.WP2Interface
public import CFSG.ClassicalInvolution.Balance.LayerGenerationInner
public import CFSG.ClassicalInvolution.Balance.PassTwoFinal
public import CFSG.ClassicalInvolution.ModelFacts.ClassicalIsFundamentalIsogeny
public import CFSG.ClassicalInvolution.ModelFacts.ClassicalIsFundamentalTwistedE6Conj
public import CFSG.ClassicalInvolution.ModelFacts.ClassicalIsFundamentalTwistedE6Roots
public import CFSG.LocalAnalysis.ComponentClassification.BadTwoComponentSubgroup
public import CFSG.LocalAnalysis.LargeEvenClassification.CyclicCongruenceCut
public import CFSG.LocalAnalysis.RankThreeEvenClassification.SignalizerImageCompletion
public import CFSG.LocalAnalysis.RankThreeEvenClassification.SignalizerPreimages
public import CFSG.LocalAnalysis.RankThreeEvenClassification.SignalizerRestrictionCompletion
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.FiniteFieldPrimeOrderFixedSubfield
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.OrderThreeNormalizer
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PGammaL2PSLRangeCentralizer
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section3.FirstCaseKleinInvolutionCount
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section3.FirstCaseKleinRestrictionSixCount
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section3.FirstCaseKleinUDecomposition
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section4.SecondCaseEquationEleven
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section4.SecondCaseEquationTen
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section4.SecondCaseEquationTenStructuralIdentities
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section4.SecondCasePSL2FieldProjectionArithmetic
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section4.SecondCasePSL2OrderPSubgroupCount
public import Certificates.Certificate10
public import Certificates.Certificate11
public import Certificates.Certificate12
public import Certificates.Certificate3
public import Certificates.Certificate4
public import Certificates.Certificate42
public import Certificates.Certificate44
public import Certificates.Certificate5
public import Certificates.Certificate6
public import Certificates.Certificate7
public import Certificates.Certificate8
public import Certificates.Certificate9
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
public import CFSG.LocalAnalysis.SignalizerFunctor.CoprimeElementaryProjectiveRank
public import CFSG.LocalAnalysis.SignalizerFunctor.ElementaryAutomorphismEnd
public import CFSG.LocalAnalysis.SignalizerFunctor.FrattiniQuotientActions
public import CFSG.LocalAnalysis.SignalizerFunctor.LinearPrimeExtension
public import CFSG.LocalAnalysis.SignalizerFunctor.LinearScalarExtension
public import CFSG.LocalAnalysis.SignalizerFunctor.MinimalIncomplete
public import CFSG.LocalAnalysis.SignalizerFunctor.PGroupFrattini
public import CFSG.LocalAnalysis.SignalizerFunctor.RankTransport
public import CFSG.LocalAnalysis.SignalizerFunctor.SolvableConjugatePairCore
public import CFSG.LocalAnalysis.SignalizerFunctor.SurjectiveSylowLifting
public import CFSG.LocalAnalysis.SignalizerFunctor.TwoQuadraticEigenvectorSpan
import CFSG.Shared.ClassicalInvolution.Asc77.AscIH8Bridge

public section

namespace CFSG.ClassicalInvolution.ModelFacts.TG3

open CFSG.ClassicalInvolution.Generic CFSG.ClassicalInvolution.Asc77
open scoped MatrixGroups

local notation "𝔽₃" => GaloisField 3 1

section Four

variable {M X : Type} [Group M] [Group X]

theorem twin_ratio_mem_ker [Finite M] (ψ : M →* X) {R₁ R₂ : Subgroup M} (e₁ : R₁ ≃* SL(2, 𝔽₃))
    (e₂ : R₂ ≃* SL(2, 𝔽₃)) (h24₁ : Nat.card (R₁.map ψ) = 24) (h24₂ : Nat.card (R₂.map ψ) = 24)
    {z : X} (hz₁ : IsUniqueInvolution (R₁.map ψ) z) (hz₂ : IsUniqueInvolution (R₂.map ψ) z) :
    sl2Inv e₂ * (sl2Inv e₁)⁻¹ ∈ ψ.ker := by
  obtain ⟨u₁, -⟩ := Uniform.uniqueInvolution_map ψ e₁ h24₁
  obtain ⟨u₂, -⟩ := Uniform.uniqueInvolution_map ψ e₂ h24₂
  rw [MonoidHom.mem_ker, map_mul, map_inv, u₁.eq hz₁, u₂.eq hz₂, mul_inv_cancel]

theorem exists_mem_ne_of_card_four {A : Subgroup X} (hA : IsElemAbelian2 A 2) {z : X} :
    ∃ w ∈ A, w ≠ 1 ∧ w ≠ z := by
  by_contra hcon
  push Not at hcon
  have hsub : (A : Set X) ⊆ {1, z} := fun w hw => by
    by_cases h1 : w = 1
    · exact Or.inl h1
    · exact Or.inr (hcon w hw h1)
  have h1 : Nat.card A ≤ 2 := by
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [← Nat.card_coe_set_eq] at this
    exact this.trans ((Set.ncard_insert_le _ _).trans (by simp))
  have h2 := hA.1
  omega

end Four

end CFSG.ClassicalInvolution.ModelFacts.TG3
