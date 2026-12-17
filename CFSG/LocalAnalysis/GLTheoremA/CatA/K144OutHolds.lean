module

import CFSG.LocalAnalysis.GLTheoremA.CatA.Y10GTriPiece
import CFSG.LocalAnalysis.GLTheoremA.CatA.Y10GInnOrth
import CFSG.LocalAnalysis.GLTheoremA.CatA.Y10GInnExc
public import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
public import CFSG.LieType.SeitzGeneration.SubfieldPairSUPhan
public import CFSG.LocalAnalysis.GLTheoremA.CatA.Y10GField
public import CFSG.Quasithin.Vol2.Ch10SecKGA318
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels

public section

namespace CFSG.LocalAnalysis.GLTheoremA.K144

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA.Y10F
  (HasLabel hasLabel_centerQuot center_centerQuot_eq_bot centerQuotAut)
open CFSG.LocalAnalysis.GLTheoremA.Y10GField (InnDiagKind FieldKind TriPiece)

section OutHolds

theorem triPiece_holds : TriPiece :=
  CFSG.LocalAnalysis.GLTheoremA.Y10GField.triPiece_of_innDiag
    CFSG.LocalAnalysis.GLTheoremA.Y10GField.innDiagOrth_holds
    CFSG.LocalAnalysis.GLTheoremA.Y10GField.innDiagExc_holds

end OutHolds

end CFSG.LocalAnalysis.GLTheoremA.K144
