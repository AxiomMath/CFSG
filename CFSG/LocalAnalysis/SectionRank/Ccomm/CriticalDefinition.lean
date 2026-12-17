module

public import CFSG.LocalAnalysis.SectionRank.Ccomm.Critical
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

public section

namespace CFSG.SectionRank.Ccomm

open Subgroup

variable {G : Type*} [Group G]

abbrev ThompsonCritical (C : Subgroup G) : Prop := IsThompsonCritical C

theorem thompsonCritical_iff (C : Subgroup G) :
    ThompsonCritical C ↔ C.Characteristic ∧
      (frattini C).map C.subtype ≤ (center C).map C.subtype ∧
      ⁅(⊤ : Subgroup G), C⁆ ≤ (center C).map C.subtype ∧
      centralizer (C : Set G) = (center C).map C.subtype := by
  rw [center_map_subtype_eq_inf_centralizer]
  rfl

end CFSG.SectionRank.Ccomm
