module

import CFSG.LocalAnalysis.SectionRank.GroupRankTransport
public import CFSG.Foundations.Basic
public import CFSG.Open.LocalVocabulary

public section

namespace CFSG.RankThree.PartOne.KLC

open Subgroup

theorem pRank_congr_mulEquiv {X Y : Type} [Group X] [Group Y] [Finite X] [Finite Y] (e : X ≃* Y)
    {p : ℕ} (_hp : 1 < p) : CFSG.pRank p X = CFSG.pRank p Y := CFSG.pRank_congr_of_mulEquiv e p

end CFSG.RankThree.PartOne.KLC
