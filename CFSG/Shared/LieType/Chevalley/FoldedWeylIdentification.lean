module

public import CFSG.LieType.Chevalley.RelativeWeylTwist
import CFSG.LieType.Chevalley.FoldedWeylIdentification
import CFSG.Monster.B.Geometry.F4Weyl

namespace CFSG.HardMathSupport.Curtis.UnitaryLevi
open CFSG.LieType.Chevalley
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem card_relWeylTwist : Nat.card (relWeylTwist TwistTag.E6) = 1152 :=
  (Nat.card_congr (foldedWeylEquiv TwistTag.E6).toEquiv).trans
    Monster.B.Geometry.card_f4WeylGroup

end CFSG.HardMathSupport.Curtis.UnitaryLevi
