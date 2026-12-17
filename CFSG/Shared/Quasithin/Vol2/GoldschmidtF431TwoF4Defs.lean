module

public import CFSG.Quasithin.Vol2.GoldschmidtF431TwoF4Defs
import CFSG.Mathlib.GroupTheory.OrderOfElement

namespace CFSG.ASVolI
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Ree
open CFSG.LieType.Ree.ReeTag
open CFSG.Quasithin.H13.F431.TwoF4
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Finite K] [CharP K F4.prime] {a : ℕ}

public theorem burnsideF4gF4Inv_zg_inv (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    zg hK ≠ 1 ∧ zg hK * zg hK = 1 :=
  burnsideF4h_tits_of_orderOf_two (orderOf_zg hK)

end CFSG.ASVolI

namespace CFSG.ASVolI
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Ree
open CFSG.LieType.Ree.ReeTag
open CFSG.Quasithin.H13.F431.TwoF4
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Finite K] [CharP K F4.prime] {a : ℕ}

public theorem burnsideF4gF4Inv_tg_inv (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    tg hK ≠ 1 ∧ tg hK * tg hK = 1 :=
  burnsideF4h_tits_of_orderOf_two (orderOf_tg hK)

end CFSG.ASVolI
