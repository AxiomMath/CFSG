module

public import CFSG.RankThree.GF2n.Stroth80.Sec3Defs
import CFSG.RankThree.GF2n.Stroth80.Sec34Trans
import CFSG.RankThree.GF2n.Stroth80.Sec34Wc

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement Matrix
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} {Z : Subgroup G} {B : Subgroup G}

public theorem Ctx.weaklyClosed_bar_LB [(Q.subgroupOf M).Normal] (hc : Ctx M Q Z B) {n : ℕ}
    (hw : Width Q Z n) (hn : 2 < n) (hno : NoA2 Q Z (LB M Q B)) (x : Mbar M Q)
    (hx : conjSubgroup x (bar M Q (LB M Q B)) ≤
      Subgroup.normalizer ((bar M Q (LB M Q B) : Subgroup (Mbar M Q)) : Set (Mbar M Q))) :
    conjSubgroup x (bar M Q (LB M Q B)) = bar M Q (LB M Q B) := by
  have h := weaklyClosed_bar_of_weaklyClosed (le_sup_left : Q ≤ LB M Q B) hc.LB_le_M
    (fun _ hm h => hc.weaklyClosed_of_3_1 hw hn hno hm h) x⁻¹ (by rwa [inv_inv])
  rwa [inv_inv] at h

end CFSG.RankThree.GF2n.Stroth80
