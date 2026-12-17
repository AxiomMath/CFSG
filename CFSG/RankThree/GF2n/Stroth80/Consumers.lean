module

public import CFSG.RankThree.GF2n.Stroth80.Defs

public section

namespace CFSG.RankThree.GF2n.Stroth80

open CFSG CFSG.CGT.Timmesfeld75 CFSG.Open CFSG.Assembly.LowTwoRank

variable {G : Type} [Group G]

theorem stroth_hyp_of_simple [Finite G] [IsSimpleGroup G]
    {M V Q : Subgroup G} (hnonab : ∃ a b : G, a * b ≠ b * a) (H : Tim79.Hyp79 M V Q) :
    StrothHyp M Q V :=
  stroth_hyp_of_hyp79 (CGT.PushingUpLit.SolKAb.pCore_two_eq_bot_of_simple_of_nonabelian hnonab) H

end CFSG.RankThree.GF2n.Stroth80
