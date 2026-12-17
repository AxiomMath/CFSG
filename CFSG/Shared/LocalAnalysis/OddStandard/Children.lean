module

public import CFSG.LocalAnalysis.OddStandard.Children

namespace CFSG.OddStandard.GlueL34
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

public theorem _root_.CFSG.OddStandard.StandardSetting.ne_bot (hS : StandardSetting G L) : L ≠ ⊥ := by
  rintro rfl
  have hs : IsSimpleGroup (↥(⊥ : Subgroup G) ⧸ Subgroup.center ↥(⊥ : Subgroup G)) :=
    hS.standard.1.2
  have hsub : Subsingleton (↥(⊥ : Subgroup G) ⧸ Subgroup.center ↥(⊥ : Subgroup G)) :=
    Quotient.instSubsingletonQuotient _
  exact @not_nontrivial _ hsub hs.toNontrivial

end CFSG.OddStandard.GlueL34
