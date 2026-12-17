module

public import CFSG.Quasithin.Background.E2Two
import CFSG.Quasithin.Background.E1ElevenIso
import CFSG.Quasithin.Background.E2TwoProofY

namespace CFSG.Quasithin.E2
variable {G : Type} [Group G] [Finite G]

public theorem nParam_star_of_kerIn_eq_bot {M H : Subgroup G} (hJ : kerIn M H = ⊥) :
    E1.nParam (⊤ : Subgroup (StarQuot M H)) = E1.nParam H := by
  have := E2P.finite_starQuot M H
  let e : StarQuot M H ≃* ↥H :=
    (QuotientGroup.quotientMulEquivOfEq (by rw [hJ, Subgroup.bot_subgroupOf])).trans
      QuotientGroup.quotientBot
  rw [E1.Eleven.nParam_top_mulEquiv e, ← E1.nParam_subgroupOf]

end CFSG.Quasithin.E2
