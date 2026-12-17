module

public import CFSG.Quasithin.EmptyFaithful.S142Statements
public import CFSG.Quasithin.Vol2.Ch12Sec8Setup
import CFSG.Quasithin.Vol2.Ch12Sec8Basic

namespace CFSG.Quasithin.S143
open CFSG.Open
variable {G : Type} [Group G] [Finite G] {T : Subgroup G} {M : Subgroup G} {L : Subgroup G}

public theorem _root_.CFSG.Quasithin.Hyp1281Two.uOfL22_le_T (h : Hyp1281Two G T M L) : uOfL22 T M ≤ T := by
  have := (h.almostSpecialHyp h.isHz_normalizer).G22_three.1
  rw [Hyp1281Two.normalizer_omegaOneCenter h] at this
  exact this

end CFSG.Quasithin.S143
