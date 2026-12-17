module

public import CFSG.RankThree.GF2n.Stroth80.Sec3Stmt
public import CFSG.RankThree.GF2n.Stroth80.Sec5Defs
import CFSG.RankThree.GF2n.Stroth80.Sec39Rt

namespace CFSG.RankThree.GF2n.Stroth80.HS6
open CFSG
open CFSG.CGT.Timmesfeld75
open CFSG.Open
open scoped commutatorElement Matrix
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} {Z : Subgroup G} {B : Subgroup G}

public theorem Vt_le_Wt (h34 : Stroth34Statement) (hc : Ctx M Q Z B) {n : ℕ} {t : G}
    (hs : Sec5Hyp hc n t) : Vt M (LB M Q B) B Z t ≤ Wt Q (Vt M (LB M Q B) B Z t) := by
  have h35 := (stroth_3_5 h34 hc hs.width hs.n_gt hs.noA2 hs.gen).2.1
  have hel := hc.Vt_isElemAbelian h35 hs.mem hs.notQ
  intro v hv
  refine ⟨hc.Vt_le_Q t hv, Subgroup.mem_centralizer_iff.mpr fun w hw => ?_⟩
  exact congrArg Subtype.val (hel.1.is_comm.comm ⟨w, hw⟩ ⟨v, hv⟩)

end CFSG.RankThree.GF2n.Stroth80.HS6
