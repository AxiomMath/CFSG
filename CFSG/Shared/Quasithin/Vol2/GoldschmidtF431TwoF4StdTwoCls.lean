module

public import CFSG.Quasithin.Vol2.GoldschmidtF431TwoF4Defs
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Quasithin.Vol2.GoldschmidtF431TwoF4StdTwoCls

namespace CFSG.ASVolI
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Ree
open CFSG.LieType.Ree.ReeTag
open CFSG.Quasithin.H13.F431.TwoF4
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Finite K] [CharP K F4.prime] {a : ℕ}

public theorem burnsideF4gF4Inv_cls (ha : 1 ≤ a) (hK : Nat.card K = 2 ^ (2 * a + 1)) (x : Gm K a)
    (hx1 : x ≠ 1) (hx2 : x * x = 1) : IsConj (zg hK) x ∨ IsConj (tg hK) x :=
  cls_gm ha hK x (orderOf_eq_two_of_involution hx1 hx2)

end CFSG.ASVolI
