module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoClassicalSetup
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Mathlib.GroupTheory.PGroup

namespace CFSG.ComponentClassification.RankTwoExceptional
open Subgroup
open CFSG.ABGLocalTools
open CFSG.ComponentClassification.RankTwoClassical (Sec3)
variable {G : Type} [Group G] [Finite G] {A : Subgroup G} {R : Subgroup G} {T : Subgroup G} {g : G}

public theorem _root_.CFSG.ComponentClassification.RankTwoClassical.Sec3.R_inf_A (hc : Sec3 A R T g) (hZA : Odd (Nat.card (center A))) :
    R ⊓ A = ⊥ := by
  have hZ : Odd (Nat.card (A ⊓ centralizer (A : Set G) : Subgroup G)) := by
    rwa [card_inf_centralizer_eq_card_center]
  refine two_in_odd_eq_bot _ _ (hc.sylowR.isPGroup.to_le inf_le_left) hZ ?_
  intro x hx
  exact mem_inf.2 ⟨(mem_inf.1 hx).2, hc.sylowR.le (mem_inf.1 hx).1⟩

end CFSG.ComponentClassification.RankTwoExceptional
