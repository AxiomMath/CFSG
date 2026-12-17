module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.LocalAnalysis.RankThreeTheoremC.AGL81TwelveLeU42O8U42

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem s16k_pRank_u42_top {X : Type} [Group X] [Finite X] (h : IsU4 X 1) :
    3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) := by
  obtain ⟨F, hF, hFcard⟩ :=
    CFSG.LocalAnalysis.RankThreeTheoremC.TwelveLe.U42O8.UFourTwo.exists_isElemAbelian_card_27 h
  exact CFSG.SectionRank.le_pRank (p := 3) (by norm_num) (H := ⊤) le_top hF
    (k := 3) (by rw [hFcard]; norm_num)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
