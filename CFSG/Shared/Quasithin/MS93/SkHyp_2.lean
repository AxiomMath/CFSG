module

public import CFSG.Quasithin.MS93.SkHyp

namespace CFSG.Quasithin.MS93.S36
open CFSG.Quasithin
open CFSG.Open
open CFSG.Quasithin.Fan86.Univ
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {T : Subgroup G} {L : Subgroup G}

public theorem _root_.CFSG.Quasithin.MS93.PUHyp.xm_baseA_eq (h : PUHyp M T L) :
    XM (puAmalgam h.le) (baseA _) = imM h.le (Xq M) := by
  rw [puAmalgam.xm_baseA, h.normalCoreIn_eq]

end CFSG.Quasithin.MS93.S36
