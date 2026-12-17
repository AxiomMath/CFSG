module

public import CFSG.LocalAnalysis.ComponentClassification.CatFC.PumpEvenTyped
import CFSG.LocalAnalysis.ComponentClassification.GrSLitFixedL34

namespace CFSG.ComponentClassification.CatFC.EvenTypedPSL
open CFSG
open Subgroup
open Matrix
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification.CatLeaf
open CFSG.ComponentClassification.CatLeafProof
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
open CFSG.ComponentClassification.OuterAutomorphisms (inner)
open CFSG.LocalAnalysis.ComponentInitial
open LinearFlag
open CFSG.ComponentClassification.UnbalancedCatalog

public theorem of_mulEquiv {τ : StatedLieTag} {n f : ℕ} {X Y : Type} [Group X] [Group Y] [Finite X]
    [Finite Y] (Φ : X ≃* Y)
    (h : ∀ M : Subgroup Y, IsPComponent 2 M → EvenOuterTypedConclusion τ n f M)
    {P : Subgroup X} (hP : IsPComponent 2 P) : EvenOuterTypedConclusion τ n f P := by
  have hM := LocalAnalysis.ComponentInitial.isPComponent_map_of_isPComponent 2 Φ hP
  obtain ⟨eZ⟩ := GrSLit.nonempty_fusionZStar_equiv_of_mulEquiv'
    (P.equivMapOfInjective Φ.toMonoidHom Φ.injective)
  rcases h _ hM with ⟨τ', n', f', hadm, hL, himp⟩ | ⟨⟨e⟩⟩ | hL
  · exact Or.inl ⟨τ', n', f', hadm, LieModel.of_mulEquiv eZ.symm hL, himp⟩
  · exact Or.inr (Or.inl ⟨eZ.trans e⟩)
  · exact Or.inr (Or.inr (LieModel.of_mulEquiv eZ.symm hL))

end CFSG.ComponentClassification.CatFC.EvenTypedPSL

namespace CFSG.ComponentClassification.CatFC.EvenTypedPSL
open CFSG
open Subgroup
open Matrix
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification.CatLeaf
open CFSG.ComponentClassification.CatLeafProof
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
open CFSG.ComponentClassification.OuterAutomorphisms (inner)
open CFSG.LocalAnalysis.ComponentInitial
open LinearFlag
open CFSG.ComponentClassification.UnbalancedCatalog

public theorem of_simple {τ : StatedLieTag} {n f : ℕ} {X Y : Type} [Group X] [Finite X] [Group Y]
    [IsSimpleGroup Y] (e : X ≃* Y)
    (hY : (∃ (τ' : StatedLieTag) (n' f' : ℕ), StatedLieAdmissible τ' n' 2 f' ∧
        Blueprint.LieModel Y τ' n' 2 f' ∧ (τ' ≠ .PSL ∨ n' ≠ 4)) ∨
      Nonempty (Y ≃* alternatingGroup (Fin 6)) ∨ Blueprint.LieModel Y .PSU 3 3 1)
    {P : Subgroup X} (hP : IsPComponent 2 P) : EvenOuterTypedConclusion τ n f P := by
  have hXs : IsSimpleGroup X := e.isSimpleGroup
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsub := ((CatalogueBPrimeJoin.pComponent_iff_subnormal_generated_quasisimple 2 P).mp hP).1
  have htop : P = ⊤ := by
    rcases Subgroup.IsSubnormal.eq_bot_or_top_of_isSimpleGroup hXs hsub with h | h
    · exfalso
      have hnt := GrSLit.nontrivial_of_isPComponent hP
      rw [h] at hnt
      exact not_nontrivial_iff_subsingleton.mpr inferInstance hnt
    · exact h
  obtain ⟨eZ⟩ := GrSLit.nonempty_fusionZStar_equiv_of_simple hP
    (((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).trans e)
  rcases hY with ⟨τ', n', f', hadm, hm, hne⟩ | ⟨⟨eA⟩⟩ | hm
  · exact EvenOuterTypedConclusion.of_ne hadm
      (LieModel.of_mulEquiv eZ.symm hm) hne
  · exact Or.inr (Or.inl ⟨eZ.trans eA⟩)
  · exact Or.inr (Or.inr (LieModel.of_mulEquiv eZ.symm hm))

end CFSG.ComponentClassification.CatFC.EvenTypedPSL
