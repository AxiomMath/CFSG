module

public import CFSG.LocalAnalysis.RankThreeUC.AGL81S15Vocab
import CFSG.LocalAnalysis.RankThreeUC.AGL81S15KFactsGroup

namespace CFSG.LocalAnalysis.RankThreeUC.S15
open CFSG.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData
open CFSG.Open
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem eq_ystar_of_simple {T T₁ T₂ : Subgroup X} (hS : IsSimpleGroup ↥(Ystar T T₁ T₂))
    {Ls : Subgroup (X ⧸ gnC T)} (hLs : GNYComponent T T₁ T₂ Ls) : Ls = Ystar T T₁ T₂ := by
  have hle : Ls ≤ Ystar T T₁ T₂ :=
    le_iSup₂ (f := fun L (_ : L ∈ {L : Subgroup (X ⧸ gnC T) | GNYComponent T T₁ T₂ L}) => L) Ls hLs
  have hnorm : Ystar T T₁ T₂ ≤ Subgroup.normalizer (Ls : Set (X ⧸ gnC T)) := by
    refine iSup₂_le fun J hJ => ?_
    by_cases hJL : J = Ls
    · subst hJL
      exact Subgroup.le_normalizer
    · have hc := kComp_holds.1 (X ⧸ gnC T) J Ls hJ.1 hLs.1 hJL
      have hcen : J ≤ Subgroup.centralizer (Ls : Set (X ⧸ gnC T)) :=
        Subgroup.commutator_eq_bot_iff_le_centralizer.1 hc
      exact hcen.trans (Subgroup.centralizer_le_normalizer _)
  have : (Ls.subgroupOf (Ystar T T₁ T₂)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hle).2 hnorm
  rcases hS.eq_bot_or_eq_top_of_normal (Ls.subgroupOf (Ystar T T₁ T₂)) with h | h
  · exfalso
    have hLsbot : Ls = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hx' : (⟨x, hle hx⟩ : ↥(Ystar T T₁ T₂)) ∈ Ls.subgroupOf (Ystar T T₁ T₂) := hx
      rw [h, Subgroup.mem_bot] at hx'
      rw [Subgroup.mem_bot]
      exact congrArg Subtype.val hx'
    have hs : IsSimpleGroup (↥Ls ⧸ Subgroup.center ↥Ls) := hLs.1.2.2.2
    obtain ⟨a, b, hab⟩ := hs.toNontrivial.exists_pair_ne
    apply hab
    have h3 : Subsingleton ↥Ls := by
      rw [hLsbot]; exact inferInstance
    obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
    rw [Subsingleton.elim a' b']
  · apply le_antisymm hle
    intro y hy
    have : (⟨y, hy⟩ : ↥(Ystar T T₁ T₂)) ∈ Ls.subgroupOf (Ystar T T₁ T₂) := by
      rw [h]; exact Subgroup.mem_top _
    exact this

end CFSG.LocalAnalysis.RankThreeUC.S15
