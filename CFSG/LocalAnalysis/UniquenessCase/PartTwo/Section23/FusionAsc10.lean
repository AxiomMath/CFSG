module

public import CFSG.GroupTheory.FusionFamilyControl
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Assembly.RankThreeEvenDefs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open CFSG.Open CFSG.GroupTheory Subgroup

theorem FamilyControlsFusion.of_le_mem {G : Type} [Group G] {F F' : Set (Subgroup G)}
    {P : Subgroup G} (h : FamilyControlsFusion F P)
    (hle : ∀ H ∈ F, ∃ H' ∈ F', H ≤ H') : FamilyControlsFusion F' P := by
  intro x y hx hy hc
  refine Relation.EqvGen.mono (fun a b hab => ?_) x y (h x y hx hy hc)
  obtain ⟨ha, hb, H, hH, g, hg, rfl⟩ := hab
  obtain ⟨H', hH', hHH'⟩ := hle H hH
  exact ⟨ha, hb, H', hH', g, hHH' hg, rfl⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22

