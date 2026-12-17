module

public import CFSG.LocalAnalysis.RankFourTheoremC.InvariantTwo.KFacts.I294K29ExcRankFinal
import CFSG.LocalAnalysis.RankFourTheoremC.InvariantTwo.KFacts.I294K29ExcRankE8Datum
public import CFSG.LocalAnalysis.RankFourTheoremC.InvariantTwo.KFacts.I294K29ExcRankP

public section

set_option linter.unusedSectionVars false

namespace CFSG.LocalAnalysis.RankFourTheoremC

section Cover


theorem e8FiveFourCover_holds : E8FiveFourCover := fun q hq =>
  ExcRank.typeCover_of_typeCoverP Nat.prime_five (ExcRank.typeCoverP_E8_of_datum q hq)

end Cover

section E8


theorem crossRankE8FiveFour_holds : CrossRankE8FiveFour :=
  crossRankE8FiveFour_of_cover e8FiveFourCover_holds

end E8

end CFSG.LocalAnalysis.RankFourTheoremC
