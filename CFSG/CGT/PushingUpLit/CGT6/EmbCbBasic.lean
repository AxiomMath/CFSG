module

public import CFSG.CGT.PushingUpLit.CGT6.EmbAltOT

public section

namespace CFSG.CGT.PushingUpLit.CGT6

open CFSG CFSG.RankThree.PartOne CFSG.Quasithin CFSG.CGT.PushingUp CFSG.Open Equiv

variable {V : Type} [CommGroup V] {m : ℕ}

theorem cb_commV_zpowers_le_fixV (hV : ∀ v : V, v ^ 2 = 1) (hm : 7 ≤ m) (hodd : Odd m)
    {Y : Subgroup (MulAut V)} (θ : Y ≃* alternatingGroup (Fin m))
    (hnat : IsNatSectionWith (altAct m) θ (commV Y) ⊥) {t : MulAut V} (ht : t ^ 2 = 1)
    (hc : ∀ y ∈ Y, t * y = y * t) : commV (Subgroup.zpowers t) ≤ fixV Y :=
  CFSG.CGT.PushingUpLit.CGT6.commV_zpowers_le_fixV hV hm hodd θ hnat ht hc

end CFSG.CGT.PushingUpLit.CGT6
