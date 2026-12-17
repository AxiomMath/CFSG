module

public import CFSG.Quasithin.EmptyFaithful.QTKELocal
import CFSG.Shared.LocalAnalysis.QuasithinUnique.QTKECore

public section

namespace CFSG.Quasithin.H13.Ch4.CentK

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin

variable {G : Type} [Group G] [Finite G]

theorem false_of_elemAbelian_quotient (hK : quasithinIsQTKECat G) {H : Subgroup G}
    (hH : pCoreOf 2 H ≠ ⊥) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {E : Subgroup (↥H ⧸ CFSG.pCore 2 ↥H)} (hE : IsElemAbelian p E)
    (hcard : Nat.card E = p ^ 3) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : CFSG.Open.pRank p H ≤ 2 :=
    CFSG.Quasithin.pRank_le_two_of_pCoreOf_ne_bot hK hH hp hp2
  have hH' : CFSG.Open.pRank p (⊤ : Subgroup ↥H) = CFSG.Open.pRank p H :=
    CFSG.Quasithin.pRank_top_subtype H
  have hq := pRank_quotient_two_top (CFSG.pCore 2 ↥H) CFSG.pCore_isPGroup hp hp2
  have h3 : 3 ≤ CFSG.Open.pRank p (⊤ : Subgroup (↥H ⧸ CFSG.pCore 2 ↥H)) :=
    CFSG.SectionRank.le_pRank hp.one_lt le_top hE hcard
  omega

end CFSG.Quasithin.H13.Ch4.CentK
