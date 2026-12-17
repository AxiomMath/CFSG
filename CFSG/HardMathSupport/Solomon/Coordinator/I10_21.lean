module

public import CFSG.HardMathSupport.Solomon.LocalBalance.Prop42CaseThreeProof
public import CFSG.HardMathSupport.Solomon.Coordinator.I10_21Fi22
public import CFSG.HardMathSupport.Solomon.Coordinator.I10_21Fi22Two
public import CFSG.HardMathSupport.Solomon.Coordinator.I10_21D4Two

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator

open CFSG.HardMathSupport.Solomon.LocalBalance

theorem input10_21_holds :
    LocalBalance.CaseThreeNs.Input10_21 := by
  refine ⟨?_, ?_⟩
  · intro G _ _ K _ hF
    obtain ⟨e⟩ := hF
    obtain ⟨V, hV, hVc⟩ := i1021_fi22_two_rank_five e
    exact (i1021_fi22_of_two_rank e hV hVc ↥K (QuotientGroup.mk' _)
      (QuotientGroup.mk'_surjective _)).trans (LocalAnalysis.RankThreeTheoremC.stepC_pRank_top_le (by norm_num) K)
  · intro G _ _ K _ hF
    obtain ⟨V, hV, hVc⟩ := i1021_d4_two_rank_four hF
    exact (i1021_d4_of_two_rank hF hV hVc ↥K (QuotientGroup.mk' _)
      (QuotientGroup.mk'_surjective _)).trans (LocalAnalysis.RankThreeTheoremC.stepC_pRank_top_le (by norm_num) K)

end CFSG.HardMathSupport.Solomon.Coordinator
