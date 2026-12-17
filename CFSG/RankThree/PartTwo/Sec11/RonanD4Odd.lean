module

public import CFSG.RankThree.PartTwo.Sec11.RonanD4OddStd
public import CFSG.RankThree.PartTwo.Sec11.RonanD4OddThree

public section

namespace CFSG.RankThree.PartTwo.Sec11

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

set_option linter.unusedSectionVars false

section Support


end Support

theorem noOuterType424D4Odd_holds :
    NoOuterType424D4Odd :=
  CFSG.RankThree.PartTwo.Sec11.noOuterType424D4Odd_of GH74.GLS.Stage2.Bender.Thm1.d4CocycleNF_holds d4OuterStdNoType424_holds
    noOuterType424D4Three_holds

end CFSG.RankThree.PartTwo.Sec11
