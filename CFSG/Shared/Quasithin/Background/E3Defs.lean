module

public import CFSG.Quasithin.Background.E3Defs
public import CFSG.Quasithin.Background.F7Basic

namespace CFSG.Quasithin.H13
open CFSG.Quasithin.E3
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mQuot_conjSub_ch62 (k : G) (X Y : Subgroup G) :
    mQuot (conjSub k X) (conjSub k Y) = mQuot X Y := by
  unfold mQuot
  rw [S152Fin.relIndex_conjSub]

end CFSG.Quasithin.H13
