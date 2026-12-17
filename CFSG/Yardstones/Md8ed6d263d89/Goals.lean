module

public import CFSG.LocalAnalysis.RankFourTheoremC.PPointExoticHolds
public import CFSG.LocalAnalysis.GL83PartI.I_24_3.IsoPlaneMain
public import CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius.Point.Open
public import CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius.OpenProved
public import CFSG.LocalAnalysis.RankFourTheoremC.RelativePair.YS03Final
public import CFSG.LocalAnalysis.RankFourTheoremC.P5.OpenTen
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.YSZeroKFacts23
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.YSKFactsKData29

public section

namespace CFSG.Yardstones.Md8ed6d263d89

theorem ys01_fischerRankFourPending : YSFischerRankFourPending :=
  fun G _ _ => CFSG.LocalAnalysis.RankFourTheoremC.fischerRankFourPending G

theorem ys04_pNonemptyConfinement :
    YSPNonemptyConfinement :=
  CFSG.LocalAnalysis.RankFourTheoremC.P5.pNonemptyConfinement_of_componentPCoreTrivial GL83.I243.gl83ComponentPCoreTrivial_holds

theorem ys07_pPointFrobenius :
    YSPPointFrobenius :=
  CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius.ysPPointFrobenius_of_weak_proved
    CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure.kFactWeakClosure_holds

theorem ys11_nongenerationList :
    CFSG.LocalAnalysis.RankFourTheoremC.GL83NongenerationList :=
  CFSG.LocalAnalysis.RankFourTheoremC.gl83NongenerationList_of_componentPCoreTrivial GL83.I243.gl83ComponentPCoreTrivial_holds

end CFSG.Yardstones.Md8ed6d263d89
