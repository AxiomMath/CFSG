module

public import CFSG.RankThree.PartTwo.Sec4.Census.DoubleCoverRanks
public import CFSG.RankThree.PartTwo.Sec4.Census.DoubleCoverRanksU42
public import CFSG.RankThree.PartTwo.Sec4.Census.DoubleCoverRanksL34
public import CFSG.RankThree.PartTwo.Sec4.Census.DoubleCoverRanksG24

public section

namespace CFSG.RankThree.PartTwo.Sec4.Census

open CFSG.Assembly.RankThreeEven (projSL projSU)

theorem twoCoverRanksOpen'' :
    TwoCoverRanksOpen'' where
  psu42 := CFSG.RankThree.PartTwo.Sec4.Census.DoubleCoverRanksTwo.noRankThreeDoubleCover_psu42
  psl34 := DoubleCoverRanksTwo.psl34_center
  g24 := CFSG.RankThree.PartTwo.Sec4.Census.DoubleCoverRanksTwo.noRankThreeDoubleCover_g24

end CFSG.RankThree.PartTwo.Sec4.Census
