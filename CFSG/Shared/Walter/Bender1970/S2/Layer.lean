module

public import CFSG.Goldschmidt.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
import CFSG.FeitThompson.OddOrderTheorem
import CFSG.Goldschmidt.Steps.Completion
import CFSG.Walter.Bender1970.S2.Layer

namespace CFSG.Goldschmidt.G37
open CFSG.GorensteinWalter
open CFSG.Open (goldschmidtOddCore goldschmidtLayer)
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {H : Subgroup G}

public theorem le_centralizer_oddCoreOf_of_isComponentOf {L : Subgroup G} (hL : IsComponentOf L H) :
    L ≤ Subgroup.centralizer (oddCoreOf H : Set G) :=
  Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    (CFSG.Walter.isComponentOf_commutator_eq_bot_of_isSolvable hL
      (CFSG.FeitThompson.isSolvable_of_odd_natCard _ (Completion.odd_card_oddCoreOf H)) (Subgroup.map_subtype_le _)
      (Completion.le_normalizer_oddCoreOf H))

end CFSG.Goldschmidt.G37
