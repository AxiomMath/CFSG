module

public import CFSG.LocalAnalysis.SectionRank.QTK.CentreFact.Defs
public import CFSG.Assembly.RankThreeEvenDefs
import CFSG.LocalAnalysis.SectionRank.QTK.A134Pi
public import CFSG.Foundations.QuasisimpleMulEquiv
public import CFSG.LocalAnalysis.SectionRank.QTK.Section
import CFSG.Shared.LocalAnalysis.SectionRank.QTK.CentreFact.Defs

public section

namespace CFSG.SectionRank.QTK.CentreFact

open Subgroup
open CFSG.Assembly.RankThreeEven (localRank)

theorem qtCentreFact_of_sub (h : QTCentreFactSub) : QTCentreFact := by
  intro K _ _ hq hK he r hr hr2 hrZ R hR hR2
  let e : (⊤ : Subgroup K) ≃* K := Subgroup.topEquiv
  have hZ : r ∣ Nat.card (center (⊤ : Subgroup K)) := by
    rwa [Nat.card_congr (Subgroup.centerCongr e).toEquiv]
  have hob := h K he ⊤ (hq.of_mulEquiv e) (hK.subgroup ⊤) r hr hr2 hZ
  exact OddBound.of_mulEquiv hr.one_lt
    (QuotientGroup.congr (center (⊤ : Subgroup K)) (center K) e (Subgroup.map_center_eq e)).symm
    hob R hR hR2

end CFSG.SectionRank.QTK.CentreFact
