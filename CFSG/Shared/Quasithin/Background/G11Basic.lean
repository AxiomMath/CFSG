module

public import CFSG.Quasithin.Background.G11Defs
import CFSG.Quasithin.Background.G11Basic

namespace CFSG.CGT.Foote82.L13Aux
open CFSG.Quasithin.G11
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem invariant_commSpace_top (L : Subgroup (GLV V)) : Invariant L (commSpace L ⊤) :=
  invariant_commSpace (fun _ hk' _ hk => L.mul_mem (L.mul_mem hk' hk) (L.inv_mem hk'))
    (invariant_top L)

end CFSG.CGT.Foote82.L13Aux
