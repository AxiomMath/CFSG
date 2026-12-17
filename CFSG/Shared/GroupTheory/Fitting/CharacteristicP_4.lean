module

public import CFSG.Foundations.Basic
import CFSG.GroupTheory.Fitting.CharacteristicP
import CFSG.Walter.AStar.Subnormal

namespace CFSG.ProperTwoGeneratedCore.Assembly
open CFSG.Open
variable {X : Type} [Group X] [Finite X]

public theorem even_card_component (hodd : pPrimeCore 2 X = ⊥) {J : Subgroup X}
    (hJ : CFSG.IsComponent J) : Even (Nat.card J) := by
  by_contra h
  have hbot := CFSG.Walter.eq_bot_of_isSubnormal_of_odd hodd hJ.2 (Nat.not_even_iff_odd.mp h)
  have : Nontrivial J := CFSG.ComponentClassification.Quasisimple.nontrivial
    ((CFSG.isComponent_iff_open J).mp hJ).2.2
  exact (J.nontrivial_iff_ne_bot.mp this) hbot

end CFSG.ProperTwoGeneratedCore.Assembly
