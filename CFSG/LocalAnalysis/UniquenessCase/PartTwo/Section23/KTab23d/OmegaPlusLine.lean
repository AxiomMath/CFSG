module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KTab23d.Defs
public import CFSG.LocalAnalysis.AGLEmbedding.LeviBlockOrthPlusBlocks
public import CFSG.Open.StatedDefs

import CFSG.ClassicalGroups.Orthogonal.StatedOmegaElementary
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplitRootData
public import CFSG.LieType.BorelTits.CompleteFlag
public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalFamilyLemmasFive
public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalFamilyLemmasSix
public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalReflectionSplitting
public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplitCoverLevi
import CFSG.CharacterTheory.Semidihedral.DihedralQuaternion
import CFSG.ClassicalGroups.Orthogonal.RootGroupFixedCard
import CFSG.GroupTheory.LocalCores.Fitting
import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBDerivedNormalSectionBound
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointActionModels
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataModelWitness
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalSemilinearDataCompatibility
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherEvenOrthogonalModel
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.IV.ComplementTransfer
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFchapter1section1.proposition_4_c
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.SE.Proposition82
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis
import CFSG.Mathlib.Algebra.Ring.Action.Rat
import CFSG.Mathlib.LinearAlgebra.DFinsupp

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KTabD

open CFSG.Open CFSG.AGLEmbedding.LeviBlock
open CFSG.ClassicalGroups.Orthogonal
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.LieType.Universal.Spin
open Matrix
open scoped Pointwise

private noncomputable def omegaPlusLineHom_Q14 (K : Type) [Field K] :
    ↥(StatedOmega (StatedQuadPlus 3 K)) →*
      ((Fin 3 ⊕ Fin 3 → K) ≃ₗ[K] (Fin 3 ⊕ Fin 3 → K)) :=
  (Subgroup.subtype (elementaryGroup (quadPlus 3 K))).comp
    (statedOmegaPlusEquiv (le_rfl : (3 : ℕ) ≤ 3)).toMonoidHom

private lemma map_lineStab_le_plusFlagStab_Q14 {K : Type} [Field K]
    {w : Fin 3 ⊕ Fin 3 → K} (hw : w ≠ 0)
    (hflag : flag 3 K 1 = Submodule.span K {w}) :
    (lineStab (StatedOmega (StatedQuadPlus 3 K)) w).map (omegaPlusLineHom_Q14 K) ≤
      plusFlagStab K 3 ({1} : Finset ℕ) := by
  intro g hg
  rw [Subgroup.mem_map] at hg
  obtain ⟨A, hA, rfl⟩ := hg
  rw [mem_plusFlagStab]
  refine ⟨(statedOmegaPlusEquiv (le_rfl : (3 : ℕ) ≤ 3) A).2, ?_⟩
  intro d hd
  obtain rfl := Finset.mem_singleton.mp hd
  obtain ⟨c, hc⟩ := mem_lineStab.mp hA
  have hc' : (omegaPlusLineHom_Q14 K A) w = c • w := by
    rw [show (omegaPlusLineHom_Q14 K A) w =
          (A : GL (Fin 3 ⊕ Fin 3) K).val *ᵥ w from
        statedOmegaPlusEquiv_app (le_rfl : (3 : ℕ) ≤ 3) A w]
    exact hc
  have hmap : (Submodule.span K {w}).map
        (omegaPlusLineHom_Q14 K A :
          (Fin 3 ⊕ Fin 3 → K) →ₗ[K] (Fin 3 ⊕ Fin 3 → K)) =
        Submodule.span K {w} :=
    (map_span_singleton_iff_Q16 (omegaPlusLineHom_Q14 K A) hw).mpr ⟨c, hc'⟩
  rw [hflag, ← MulAction.mem_stabilizer_iff,
    Submodule.mem_stabilizer_submodule_iff_map_eq]
  exact hmap

private lemma plusFlagStab_le_map_lineStab_Q14 {K : Type} [Field K]
    {w : Fin 3 ⊕ Fin 3 → K} (hw : w ≠ 0)
    (hflag : flag 3 K 1 = Submodule.span K {w}) :
    plusFlagStab K 3 ({1} : Finset ℕ) ≤
      (lineStab (StatedOmega (StatedQuadPlus 3 K)) w).map (omegaPlusLineHom_Q14 K) := by
  intro g hg
  have hg' := mem_plusFlagStab.mp hg
  let g' : Gom (quadPlus 3 K) := ⟨g, hg'.1⟩
  rw [Subgroup.mem_map]
  refine ⟨(statedOmegaPlusEquiv (le_rfl : (3 : ℕ) ≤ 3)).symm g', ?_, ?_⟩
  · rw [mem_lineStab]
    have hstab : g • flag 3 K 1 = flag 3 K 1 := hg'.2 1 (by simp)
    have hmap : (flag 3 K 1).map
          (g : (Fin 3 ⊕ Fin 3 → K) →ₗ[K] (Fin 3 ⊕ Fin 3 → K)) = flag 3 K 1 := by
      rw [← MulAction.mem_stabilizer_iff,
        Submodule.mem_stabilizer_submodule_iff_map_eq] at hstab
      exact hstab
    rw [hflag] at hmap
    obtain ⟨c, hc⟩ := (map_span_singleton_iff_Q16 g hw).mp hmap
    have hAw : ((((statedOmegaPlusEquiv (le_rfl : (3 : ℕ) ≤ 3)).symm g' :
        GL (Fin 3 ⊕ Fin 3) K) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K)) *ᵥ w =
        g'.app w :=
      statedOmegaPlusEquiv_symm_app (le_rfl : (3 : ℕ) ≤ 3) g' w
    exact ⟨c, hAw.trans hc⟩
  · change ((statedOmegaPlusEquiv (le_rfl : (3 : ℕ) ≤ 3))
          ((statedOmegaPlusEquiv (le_rfl : (3 : ℕ) ≤ 3)).symm g') :
        (Fin 3 ⊕ Fin 3 → K) ≃ₗ[K] (Fin 3 ⊕ Fin 3 → K)) = g
    rw [MulEquiv.apply_symm_apply]

theorem exists_injective_hom_map_lineStab_eq_plusFlagStab {K : Type} [Field K] :
    ∃ f : ↥(StatedOmega (StatedQuadPlus 3 K)) →*
        ((Fin 3 ⊕ Fin 3 → K) ≃ₗ[K] (Fin 3 ⊕ Fin 3 → K)),
      Function.Injective f ∧
        (lineStab (StatedOmega (StatedQuadPlus 3 K))
          (Pi.single (Sum.inl ⟨0, by omega⟩) 1)).map f = plusFlagStab K 3 ({1} : Finset ℕ) := by
  refine ⟨omegaPlusLineHom_Q14 K, ?_, le_antisymm ?_ ?_⟩
  · intro A B hAB
    exact (statedOmegaPlusEquiv (le_rfl : (3 : ℕ) ≤ 3)).injective (Subtype.val_injective hAB)
  · exact map_lineStab_le_plusFlagStab_Q14 leviE0_ne KAdjE.flag_three_one_eq_span_singleton_E02
  · exact plusFlagStab_le_map_lineStab_Q14 leviE0_ne KAdjE.flag_three_one_eq_span_singleton_E02

end CFSG.LocalAnalysis.UniquenessCase.UC22.KTabD
