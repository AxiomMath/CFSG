module

public import CFSG.LocalAnalysis.OddStandard.SwapPartner.InputLShape
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum.Prime

namespace CFSG.OddStandard.AltStdSec.SwapPartner
open Subgroup
open scoped commutatorElement
variable {X : Type*} [Group X] {t : X} {Sg : Subgroup X} {V : Subgroup X}

public theorem _root_.CFSG.OddStandard.AltStdSec.SwapPartner.SwapShape.center_abar_eq_bot (h : SwapShape t Sg V) :
    Subgroup.center (⁅Sg, Sg⁆ : Subgroup X) = ⊥ := by
  have : IsSimpleGroup (⁅Sg, Sg⁆ : Subgroup X) := h.isSimpleGroup_commutator_sg
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
    (Subgroup.center (⁅Sg, Sg⁆ : Subgroup X)) with hbot | htop
  · exact hbot
  · exfalso
    have : IsMulCommutative (⁅Sg, Sg⁆ : Subgroup X) :=
      Subgroup.center_eq_top_iff.mp htop
    have hprime : (Nat.card (⁅Sg, Sg⁆ : Subgroup X)).Prime :=
      (Group.is_simple_iff_prime_card (α := (⁅Sg, Sg⁆ : Subgroup X))).mp inferInstance
    rw [h.card_commutator_sg] at hprime
    norm_num at hprime

end CFSG.OddStandard.AltStdSec.SwapPartner
