module

public import CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.SignalizerTrivialSporadicD2
public import CFSG.LocalAnalysis.RankFourTheoremC.PPointExoticSigMcL

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.SignalizerTrivial

open CFSG.Blueprint CFSG.LocalAnalysis.RankFourTheoremC CFSG.AGLEmbeddingD2


theorem signalizerTrivialMcL_holds : SignalizerTrivialMcL := by
  intro K _ _ hK
  obtain ⟨e⟩ := hK
  obtain ⟨eC⟩ := CFSG.Sporadic.Bridge.McL.nonempty_mulEquiv
  have e' : K ≃* NativeSporadic.McL := e.trans eC.symm
  exact signalizerTrivialOn_of_d2Heis Nat.prime_five d2HeisLocalAt_mcl (signalizerAutAt_mcl rfl)
    ⟨e⟩ (Sporadic.Recognition.LyonsSims.center_eq_bot_of_equiv_mcl e')

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.SignalizerTrivial
