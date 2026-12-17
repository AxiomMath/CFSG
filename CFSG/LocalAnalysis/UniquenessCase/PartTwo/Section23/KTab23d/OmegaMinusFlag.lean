module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KTab23d.Defs
public import CFSG.Open.StatedDefs
public import CFSG.LocalAnalysis.AGLEmbedding.LeviBlockOrthMinusCuts
public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailModelCoordinates

import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailModelTransport
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointPlusBorelBasic
import CFSG.LocalAnalysis.AGLEmbedding.LeviBlockOrthMinusResGroup
import CFSG.ClassicalGroups.Orthogonal.StatedOmegaElementary
public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalFamilyLemmasFive
public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalFamilyLemmasSix
public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalReflectionSplitting
public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalStandardFormsRegular
public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailPolar
public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailWeylLift
import CFSG.CharacterTheory.Semidihedral.DihedralQuaternion
import CFSG.ClassicalGroups.Orthogonal.RootGroupFixedCard
import CFSG.GroupTheory.LocalCores.Fitting
import CFSG.LieType.Steinberg.Exceptional.E6E7
import CFSG.LieType.Steinberg.Families
import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBDerivedNormalSectionBound
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointActionModels
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataModelWitness
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalSemilinearDataCompatibility
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherEvenOrthogonalModel
import CFSG.LocalAnalysis.SectionRank.ClassicalOdd
import CFSG.LocalAnalysis.SectionRank.EvenCover.LinearStep
import CFSG.LocalAnalysis.SectionRank.SporadicCover
import CFSG.Sporadic.Th.F2Spec
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.IV.ComplementTransfer
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFchapter1section1.proposition_4_c
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.SE.Proposition82
import TauCeti.LinearAlgebra.CliffordAlgebra.Monomials
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis
import CFSG.LieType.Steinberg.G2.Perfect
import CFSG.LieType.Universal.Spin.Structure.Entries
import CFSG.LieType.Universal.Spin.Structure.Levels
import CFSG.LieType.Universal.Spin.Structure.Spinor
import CFSG.Mathlib.LinearAlgebra.DFinsupp
import CFSG.Shared.LocalAnalysis.AGLEmbedding.LeviBlockOrthMinusCuts

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KTabD

open CFSG.Open
open CFSG.AGLEmbedding.LeviBlock
open CFSG.ClassicalGroups.Orthogonal
open CFSG.ComponentClassification.CatalogueBOrthogonalPointPlusBorel
open CFSG.LieType.Universal.Spin
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open scoped Pointwise

private lemma pi_single_inl_ne_zero_Q16 {K : Type} [Field K] (k : ℕ) :
    (Pi.single (Sum.inl (⟨0, by omega⟩ : Fin ((k + 3) - 1))) (1 : K) :
      Fin ((k + 3) - 1) ⊕ Fin ((k + 3) - 1) ⊕ Fin 2 → K) ≠ 0 := by
  intro h
  have h1 : (1 : K) = 0 := by
    simpa using congrFun h (Sum.inl (⟨0, by omega⟩ : Fin ((k + 3) - 1)))
  exact one_ne_zero h1

private lemma lineStab_statedQuadMinus_eq_span_Q16 {K : Type} [Field K] {b c : K} (k : ℕ)
    (w : Fin ((k + 3) - 1) ⊕ Fin ((k + 3) - 1) ⊕ Fin 2 → K) :
    lineStab (StatedOmega (StatedQuadMinus (k + 3) K b c)) w =
      statedDerivedSubspaceStabilizer (StatedQuadMinus (k + 3) K b c)
        (Submodule.span K {w}) := by
  ext γ
  by_cases hw : w = 0
  · subst hw
    rw [mem_lineStab, mem_statedDerivedSubspaceStabilizer, Submodule.span_zero_singleton,
      Submodule.map_bot]
    simp
  · rw [mem_lineStab, mem_statedDerivedSubspaceStabilizer,
      map_span_singleton_iff_Q16 (toLinEquiv _ K γ.val) hw]
    simp only [toLinEquiv_apply]

private lemma span_symm_eq_tailFlag_Q16 {K : Type} [Field K] {b c : K} (k : ℕ) :
    (Submodule.span K {(Pi.single (Sum.inl (⟨0, by omega⟩ : Fin ((k + 3) - 1))) (1 : K) :
        Fin ((k + 3) - 1) ⊕ Fin ((k + 3) - 1) ⊕ Fin 2 → K)}).map
      (minusTailIsometry (k + 3) K b c).symm.toLinearMap =
      tailFlag K (Fin 2 → K) (k + 2) 1 := by
  have hsymm : (minusTailIsometry (k + 3) K b c).symm
        (Pi.single (Sum.inl (⟨0, by omega⟩ : Fin ((k + 3) - 1))) (1 : K) :
          Fin ((k + 3) - 1) ⊕ Fin ((k + 3) - 1) ⊕ Fin 2 → K) =
        hypVec K (Fin 2 → K) (Sum.inl (0 : Fin (k + 2))) := by
    rw [QuadraticMap.IsometryEquiv.symm_apply_eq]
    exact (NatBorelIrr.minusTailIsometry_hypVec_inl (k := k) 0).symm
  rw [Submodule.map_span, Set.image_singleton]
  let y : (Fin ((k + 3) - 1) ⊕ Fin ((k + 3) - 1) → K) × (Fin 2 → K) :=
    (minusTailIsometry (k + 3) K b c).symm
      (Pi.single (Sum.inl (⟨0, by omega⟩ : Fin ((k + 3) - 1))) (1 : K) :
        Fin ((k + 3) - 1) ⊕ Fin ((k + 3) - 1) ⊕ Fin 2 → K)
  change Submodule.span K {y} = tailFlag K (Fin 2 → K) (k + 2) 1
  rw [show y = hypVec K (Fin 2 → K) (Sum.inl (0 : Fin (k + 2))) from hsymm, tailFlag]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hv
    exact ⟨0, by simp, hv.symm⟩
  · rintro ⟨j, hj, rfl⟩
    have hjval : (j : ℕ) = 0 := Nat.lt_one_iff.mp hj
    have hj0 : j = 0 := Fin.ext (by simpa using hjval)
    subst hj0
    rfl

theorem exists_mulEquiv_lineStab_map_eq_orthParab {K : Type} [Field K] [Finite K] [CharP K 2]
    {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (k : ℕ) :
    ∃ φ : ↥(StatedOmega (StatedQuadMinus (k + 3) K b c)) ≃*
        ↥(orthElementaryGroup (quadTail (k + 2) (minusTailForm K b c))),
      (lineStab (StatedOmega (StatedQuadMinus (k + 3) K b c))
        (Pi.single (Sum.inl ⟨0, by omega⟩) 1)).map φ.toMonoidHom =
          orthParab (k + 2) (minusTailForm K b c) ![0, 1] := by
  have hQ : ⇑(quadMinus (k + 3) K b c) = StatedQuadMinus (k + 3) K b c :=
    coe_quadMinus (k + 3) K b c
  have hE : ⁅TauCeti.QuadraticMap.orthogonalGroup (quadMinus (k + 3) K b c),
      TauCeti.QuadraticMap.orthogonalGroup (quadMinus (k + 3) K b c)⁆ =
      elementaryGroup (quadMinus (k + 3) K b c) :=
    commutator_orthogonalGroup_quadMinus_of_two_le (n := k + 3) (by omega) hirr
  refine ⟨tailOmegaEquiv (minusTailIsometry (k + 3) K b c) hQ hE, ?_⟩
  rw [lineStab_statedQuadMinus_eq_span_Q16 (k := k),
    tailOmegaEquiv_subspaceStabilizer (minusTailIsometry (k + 3) K b c) hQ hE,
    span_symm_eq_tailFlag_Q16 (k := k)]
  exact KAdjE.stabilizer_tailFlag_one_eq_orthParab_I03 (minusTailForm K b c)

end CFSG.LocalAnalysis.UniquenessCase.UC22.KTabD
