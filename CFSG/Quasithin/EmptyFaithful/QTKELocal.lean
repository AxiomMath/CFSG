module

public import CFSG.LocalAnalysis.QuasithinUnique.QTKECore
public import CFSG.Quasithin.Background.A1bPGroups
import CFSG.Shared.LocalAnalysis.QuasithinUnique.QTKECore
import CFSG.Shared.LocalAnalysis.RankThreeCoreUniqueness.LocalCore

public section

open CFSG.QuasithinUnique (quasithinIsQTKECat)

namespace CFSG.Quasithin

open CFSG.Open

variable {G : Type} [Group G] [Finite G]

theorem kGroup_of_ne_top (hK : quasithinIsQTKECat G) {H : Subgroup G}
    (hH : H ≠ ⊤) : CFSG.SectionRank.IsKGroupCat H :=
  EvenSporadicStandard.HSStd.Zassenhaus.isKGroupCat_of_kProper_aux hK.1 hH

theorem stronglyQuasithin_of_pCoreOf_ne_bot (hK : quasithinIsQTKECat G)
    {H : Subgroup G} (hH : pCoreOf 2 H ≠ ⊥) : CFSG.Open.SQTKTauCeti.StronglyQuasithin H := by
  intro p hp hp2
  have : Fact p.Prime := ⟨hp⟩
  have h := pRank_top_subtype (p := p) H
  change CFSG.Open.pRank p (⊤ : Subgroup H) ≤ 2
  rw [h]
  exact pRank_le_two_of_pCoreOf_ne_bot hK hH hp hp2

theorem kGroup_of_pCoreOf_ne_bot (hK : quasithinIsQTKECat G)
    (hs : IsSimpleGroup G) (hnab : ∃ a b : G, a * b ≠ b * a) {H : Subgroup G}
    (hH : pCoreOf 2 H ≠ ⊥) : CFSG.SectionRank.IsKGroupCat H :=
  haveI := hs
  kGroup_of_ne_top hK (CFSG.QuasithinUnique.ne_top_of_pCoreOf_ne_bot_of_simple hnab hH)

end CFSG.Quasithin
