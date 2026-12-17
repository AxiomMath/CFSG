module

public import CFSG.Quasithin.Background.F7Basic
public import CFSG.Quasithin.Background.TwoReduced

namespace CFSG.Quasithin.H13.F431.L3
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem centerOf_conjSub (g : G) (S : Subgroup G) :
    centerOf (conjSub g S) = conjSub g (centerOf S) := by
  unfold centerOf
  rw [conjSub_inf, conjSub_centralizer]

end CFSG.Quasithin.H13.F431.L3
