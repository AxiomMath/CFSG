module

public import CFSG.GH74.Generic.GKFCover
public import CFSG.RankThree.PartTwo.Sec4.Statements
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
import CFSG.Shared.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecS

@[expose] def FactJ4Multiplier : Prop :=
  ¬ 3 ∣ Nat.card
    (CFSG.RankThree.PerfectCover.hopfMultiplier (CFSG.RankThree.PartTwo.Sec4.Spor .J4))

end CFSG.Quasithin.Vol2.Ch11.SecS

namespace CFSG.Quasithin.Vol2.Ch11.SecS.C11AmS.S12

theorem not_three_dvd_card_center_of_J4 (hJ4M : SecS.FactJ4Multiplier)
    {K : Type} [Group K] [Finite K] (hK : CFSG.GorensteinWalter.IsQuasisimple K)
    (e : K ⧸ Subgroup.center K ≃* CFSG.RankThree.PartTwo.Sec4.Spor .J4) :
    ¬ 3 ∣ Nat.card (Subgroup.center K) := fun h3 =>
  hJ4M (h3.trans (CFSG.GH74.Generic.card_center_dvd_hopfMultiplier (H13.isQuasisimple_of_gw hK) e))

end CFSG.Quasithin.Vol2.Ch11.SecS.C11AmS.S12
