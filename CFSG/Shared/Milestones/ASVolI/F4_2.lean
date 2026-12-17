module

public import CFSG.Milestones.ASVolI.F4
import CFSG.Milestones.ASVolI.F45.TitsLoc
import CFSG.Quasithin.Vol2.GoldschmidtF431TitsGeoBridge

namespace CFSG.ASVolI
open CFSG.Quasithin
open CFSG.Quasithin.TitsGeo
open CFSG.Quasithin.RankTwoAmalgam
open CFSG.Quasithin.RankTwoAmalgam.Completion
open CFSG.ASVolI.ChF
variable {α : RankTwoAmalgam.{0}} {Y : Type} [Group Y]

public theorem burnsideF46_card_orbit_l (c : α.Completion Y) (hc : c.IsFaithful) {n : ℕ}
    {ph : GPath α.graphHat n} (h0 : ph 0 = lhat) :
    Nat.card ↥(pathOrbit (stv c c.lv) ((c.graphCovering hc).pathMap ph)) = (α.gam2 ph).index := by
  have e := burnsideF45_card_pathOrbit c (burnsideF46_pathMap_zero_l c hc h0)
  show Nat.card ↥{r | ∃ g ∈ stv c c.lv, g • (c.graphCovering hc).pathMap ph = r} = _
  rw [e, stabPath_eq_map_gam2 c hc ph h0, burnsideF46_stv_lv_eq_map,
    Subgroup.relIndex_map_map_of_injective _ _ (f2_injective c hc), Subgroup.relIndex_top_right]

end CFSG.ASVolI
