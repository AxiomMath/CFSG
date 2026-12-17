module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.Setting
import CFSG.LocalAnalysis.ComponentClassification.CatalogueKProperGroups

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
open CFSG.Open
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ} {P : Sylow p G} {M : Subgroup G}

public theorem isKGroup_centralizer (hS : Situation G p P M) {a : G} (ha : a ≠ 1) :
    CFSG.IsKGroup ↥(centralizer ({a} : Set G)) := by
  have : IsSimpleGroup G := hS.simple
  refine CFSG.ComponentClassification.CatalogueKProper.proper_subgroup_isKGroup
    (CFSG.ComponentClassification.CatalogueKProper.open_isKProper_iff.1
      hS.toGlobal.d1Global.kProper) _ ?_
  intro htop
  have hc : a ∈ center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ centralizer ({a} : Set G) := htop ▸ Subgroup.mem_top g
    exact Subgroup.mem_centralizer_singleton_iff.1 hg
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G) with h | h
  · exact ha (by simpa [h] using hc)
  · obtain ⟨b, c, hbc⟩ := hS.nonab
    exact hbc (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b) c).symm

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
