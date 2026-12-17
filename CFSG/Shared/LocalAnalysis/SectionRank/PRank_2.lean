module

public import CFSG.Assembly.RankThreeEvenDefs
import CFSG.LocalAnalysis.SectionRank.PRank

namespace CFSG.RankThree.PartTwo.Sec19.Census194.RonanC194.OmegaEven
open CFSG
open CFSG.Open
open CFSG.SectionRank

public theorem localRank_le_pRank_top {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    CFSG.Assembly.RankThreeEven.localRank p G ≤ CFSG.Open.pRank p (⊤ : Subgroup G) := by
  refine csSup_le' ?_
  rintro _ ⟨H, -, rfl⟩
  exact pRank_mono hp.one_lt le_top

end CFSG.RankThree.PartTwo.Sec19.Census194.RonanC194.OmegaEven
