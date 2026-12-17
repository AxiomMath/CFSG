module

public import CFSG.Foundations.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.RankThree.PartOne.Torsion37

open CFSG Subgroup

variable {G G' : Type} [Group G] [Group G']

theorem inSubgroup_center_map (f : G →* G') (hf : Function.Injective f) (K : Subgroup G) :
    inSubgroup Subgroup.center (K.map f) = (inSubgroup Subgroup.center K).map f := by
  unfold inSubgroup
  rw [← center_map_mulEquiv (K.equivMapOfInjective f hf), Subgroup.map_map, Subgroup.map_map]
  rfl

theorem inSubgroup_frattini_map (f : G →* G') (hf : Function.Injective f) (K : Subgroup G) :
    inSubgroup frattini (K.map f) = (inSubgroup frattini K).map f := by
  unfold inSubgroup
  rw [← frattini_map_mulEquiv (K.equivMapOfInjective f hf), Subgroup.map_map, Subgroup.map_map]
  rfl

end CFSG.RankThree.PartOne.Torsion37
