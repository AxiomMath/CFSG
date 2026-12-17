module

public import CFSG.FeitThompson.Foundations.SubgroupOrderAndIndex
import Mathlib.Algebra.Order.Ring.Abs
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

open Pointwise

namespace CFSG.FeitThompson

public section

set_option autoImplicit true
set_option maxSynthPendingDepth 3

variable {G : Type*} [Group G]

theorem odd_natCard_subgroup (hG : Odd (Nat.card G)) (H : Subgroup G) : Odd (Nat.card H) :=
  hG.of_dvd_nat H.card_subgroup_dvd_card

theorem odd_natCard_lt_natCard_of_ne_top [Finite G] (hG : Odd (Nat.card G)) {H : Subgroup G}
    (hH : H ≠ ⊤) : Nat.card H < Nat.card G ∧ Odd (Nat.card H) :=
  ⟨natCard_lt_natCard_of_ne_top hH, odd_natCard_subgroup hG H⟩

end

end CFSG.FeitThompson
