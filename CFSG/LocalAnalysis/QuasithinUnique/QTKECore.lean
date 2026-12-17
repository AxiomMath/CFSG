module

public import CFSG.LocalAnalysis.SectionRank.SQT
public import CFSG.LocalAnalysis.SectionRank.PRank
public import CFSG.LocalAnalysis.RankThreeEvenClassification.Helpers
public import CFSG.LocalAnalysis.RankThreeCoreUniqueness.LocalCore
public import CFSG.Open.SQTKSimpleListTauCeti
public import CFSG.LocalAnalysis.QuasithinUnique.Reduction
import CFSG.Shared.LocalAnalysis.RankThreeCoreUniqueness.LocalCore

public section

namespace CFSG.QuasithinUnique

open CFSG.Open

@[expose] def quasithinIsQTKECat (G : Type) [Group G] [Finite G] : Prop :=
  CFSG.Assembly.Quasithin.QTKEOver CFSG.Blueprint.Catalog G

variable {G : Type} [Group G]

theorem isStronglyQuasithin_of_pCoreOf_ne_bot_of_evenRank [Finite G]
    (he : CFSG.Assembly.evenRank G ≤ 2) {P : Subgroup G} (hP : pCoreOf 2 P ≠ ⊥) :
    CFSG.IsStronglyQuasithin P := by
  rw [CFSG.SectionRank.isStronglyQuasithin_iff]
  intro p hp hp2
  have hloc : IsTwoLocal (Subgroup.normalizer (pCoreOf 2 P : Set G)) :=
    ⟨pCoreOf 2 P, hP, CFSG.RankThreeCoreUniqueness.Helpers.pCoreOf_isPGroup 2 P, rfl⟩
  have hPN : P ≤ Subgroup.normalizer (pCoreOf 2 P : Set G) :=
    CFSG.RankThreeCoreUniqueness.Helpers.localGroup_le_normalizer_pCoreOf 2 P
  have h1 : CFSG.Open.pRank p (⊤ : Subgroup P) ≤ CFSG.Open.pRank p P := by
    have h := CFSG.SectionRank.pRank_le_map hp.one_lt P.subtype P.subtype_injective ⊤
    rwa [Subgroup.map_top, Subgroup.range_subtype] at h
  calc CFSG.Open.pRank p (⊤ : Subgroup P) ≤ CFSG.Open.pRank p P := h1
    _ ≤ CFSG.Open.pRank p (Subgroup.normalizer (pCoreOf 2 P : Set G)) :=
        CFSG.SectionRank.pRank_mono hp.one_lt hPN
    _ ≤ CFSG.Assembly.evenRank G :=
        CFSG.RankThreeEvenClassification.Helpers.pRank_le_evenRank p hp hp2 _ hloc
    _ ≤ 2 := he

theorem qtkeCore_of_cat [Finite G] [IsSimpleGroup G] (hnonab : ∃ a b : G, a * b ≠ b * a)
    (h : quasithinIsQTKECat G) : QTKECore G :=
  ⟨fun _ hP => ⟨isStronglyQuasithin_of_pCoreOf_ne_bot_of_evenRank h.2.2 hP,
    EvenSporadicStandard.HSStd.Zassenhaus.isKGroupCat_of_kProper_aux h.1 (ne_top_of_pCoreOf_ne_bot_of_simple hnonab hP)⟩, h.2.1, h.2.2⟩

@[expose] def TCKGroupBridgeSQT : Prop :=
  ∀ (X : Type) [Group X] [Finite X], CFSG.IsStronglyQuasithin X →
    CFSG.Open.SQTKTauCeti.KGroup X → CFSG.SectionRank.IsKGroupCat X

theorem tcKGroup_of_kProper (hK : CFSG.Assembly.KProper CFSG.Assembly.InCatalog G)
    {P : Subgroup G} (hP : P ≠ ⊤) : CFSG.Open.SQTKTauCeti.KGroup P :=
  CFSG.KCore.KProperNonab.kGroupNonab CFSG.Assembly.inCatalog_isoInvariant hK P hP

theorem qtkeCore_of_tauCeti (hB : TCKGroupBridgeSQT) [Finite G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) (h : CFSG.Assembly.Quasithin.quasithinIsQTKE G) :
    QTKECore G :=
  ⟨fun P hP =>
    have hSQT := isStronglyQuasithin_of_pCoreOf_ne_bot_of_evenRank h.2.2 hP
    ⟨hSQT, hB P hSQT (tcKGroup_of_kProper h.1 (ne_top_of_pCoreOf_ne_bot_of_simple hnonab hP))⟩,
    h.2.1, h.2.2⟩

end CFSG.QuasithinUnique

end

namespace CFSG.Quasithin
open CFSG.QuasithinUnique (quasithinIsQTKECat)
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem pRank_le_two_of_isTwoLocal (hK : quasithinIsQTKECat G)
    {H : Subgroup G} (hH : IsTwoLocal H) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    CFSG.Open.pRank p H ≤ 2 :=
  (CFSG.RankThreeEvenClassification.Helpers.pRank_le_evenRank p hp hp2 H hH).trans hK.2.2

end CFSG.Quasithin

namespace CFSG.Quasithin.H13
open CFSG.Open
open CFSG.Blueprint
open CFSG.QuasithinUnique
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.H13.Ch4.pRank_le_two_of_isTwoLocal [Finite G] (hQ : quasithinIsQTKECat G) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {H : Subgroup G} (hH : IsTwoLocal H) : CFSG.Open.pRank p H ≤ 2 :=
  (CFSG.RankThreeEvenClassification.Helpers.pRank_le_evenRank p hp hp2 H hH).trans hQ.2.2

end CFSG.Quasithin.H13
