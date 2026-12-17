module

public import CFSG.GroupTheory.LocalCores.Components
public import CFSG.LocalAnalysis.ComponentClassification.Helpers
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Shared.Open.Defs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

private theorem k329pg8_le_normalizer {C : Type} [Group C] {ι : Type} (Lf : ι → Subgroup C)
    (hc : ∀ i j, i ≠ j → ⁅Lf i, Lf j⁆ = ⊥) (i : ι) :
    (⨆ j, Lf j) ≤ Subgroup.normalizer (Lf i : Set C) := by
  refine iSup_le fun j => ?_
  by_cases hji : j = i
  · subst hji
    exact Subgroup.le_normalizer
  · exact (Subgroup.commutator_eq_bot_iff_le_centralizer.mp (hc j i hji)).trans
      (Subgroup.centralizer_le_normalizer (Lf i : Set C))

private theorem k329pg8_isComponent {C : Type} [Group C] {ι : Type} (Lf : ι → Subgroup C)
    (hq : ∀ i, CFSG.Open.IsQuasisimple ↥(Lf i))
    (hc : ∀ i j, i ≠ j → ⁅Lf i, Lf j⁆ = ⊥) (i : ι) :
    CFSG.IsComponent ((Lf i).subgroupOf (⨆ j, Lf j)) := by
  refine ⟨?_, ?_⟩
  · exact CFSG.LocalCores.isQuasisimple_of_mulEquiv
      (Subgroup.subgroupOfEquivOfLe (le_iSup Lf i)).symm (Quasithin.E2.isQuasisimple_of_open (hq i))
  · exact Subgroup.Normal.isSubnormal
      ((Subgroup.normal_subgroupOf_iff_le_normalizer (le_iSup Lf i)).2
        (k329pg8_le_normalizer Lf hc i))

theorem k329_normal_quasisimple_eq_factor {C : Type} [Group C] [Finite C] {ι : Type} [Fintype ι]
    (Lf : ι → Subgroup C) (hq : ∀ i, CFSG.Open.IsQuasisimple ↥(Lf i))
    (hc : ∀ i j, i ≠ j → ⁅Lf i, Lf j⁆ = ⊥) (N : Subgroup C) (hNL : N ≤ ⨆ i, Lf i)
    (hNn : (N.subgroupOf (⨆ i, Lf i)).Normal) (hNq : CFSG.Open.IsQuasisimple ↥N) :
    ∃ i, N = Lf i := by
  let L : Subgroup C := ⨆ i, Lf i
  have hLf_le : ∀ i, Lf i ≤ L := fun i => le_iSup Lf i
  have hLf_norm : ∀ i, L ≤ Subgroup.normalizer (Lf i : Set C) := fun i => k329pg8_le_normalizer Lf hc i
  have hLf_comp : ∀ i, CFSG.IsComponent ((Lf i).subgroupOf L) :=
    fun i => k329pg8_isComponent Lf hq hc i
  by_cases hcase : ∃ i, (Lf i).subgroupOf L ≤ N.subgroupOf L
  · obtain ⟨i, hi⟩ := hcase
    have hLN : Lf i ≤ N :=
      CFSG.LocalCores.le_of_subgroupOf_le (K := Lf i) (H := N) (L := L) (hLf_le i) hi
    have hnorm : ((Lf i).subgroupOf N).Normal :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hLN).2 (hNL.trans (hLf_norm i))
    rcases CFSG.LocalCores.quasisimple_normal_subgroups (Quasithin.E2.isQuasisimple_of_open hNq) hnorm with
      htop | hcenter
    · refine ⟨i, le_antisymm (Subgroup.subgroupOf_eq_top.mp htop) hLN⟩
    · exfalso
      refine (AGLEmbedding.LeviBlock.orthMinus_not_isQuasisimple_of_comm (S := ↥(Lf i)) ?_) (hq i)
      intro a b
      apply Subtype.ext
      have ha : (⟨(a : C), hLN a.2⟩ : ↥N) ∈ Subgroup.center ↥N :=
        hcenter (Subgroup.mem_subgroupOf.mpr a.2)
      have h := (Subgroup.mem_center_iff.mp ha) (⟨(b : C), hLN b.2⟩ : ↥N)
      exact congrArg (Subtype.val : ↥N → C) h.symm
  · push Not at hcase
    have hcomm : ∀ i, ⁅(Lf i).subgroupOf L, N.subgroupOf L⁆ = ⊥ := fun i =>
      (CFSG.LocalCores.component_normal_subgroup (hLf_comp i) hNn).resolve_left (hcase i)
    have hcomm' : ∀ i, ⁅Lf i, N⁆ = ⊥ := fun i => by
      have h := CFSG.LocalCores.commutator_inf_eq_bot_of_subgroupOf (K := Lf i) (H := N)
        (L := L) (hLf_le i) (hcomm i)
      rwa [inf_eq_left.mpr hNL] at h
    have hle_cent : L ≤ Subgroup.centralizer (N : Set C) :=
      iSup_le fun i => Subgroup.commutator_eq_bot_iff_le_centralizer.mp (hcomm' i)
    refine absurd hNq (AGLEmbedding.LeviBlock.orthMinus_not_isQuasisimple_of_comm (S := ↥N) ?_)
    intro a b
    apply Subtype.ext
    have ha : (a : C) ∈ Subgroup.centralizer (N : Set C) := hle_cent (hNL a.2)
    exact (Subgroup.mem_centralizer_iff.mp ha (b : C) b.2).symm

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
