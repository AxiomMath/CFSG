module

public import CFSG.Quasithin.EmptyFaithful.GoldschmidtJ4LocDef
import CFSG.Sporadic.J4

namespace CFSG.Quasithin.H13.S126C
open CFSG.Quasithin
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4.QT
open CFSG.Quasithin.J4Loc
open scoped Pointwise

public theorem z0_mul_self :
    z0 * z0 = 1 := by
  change eta uJ 11 1131 * eta uJ 11 1131 = 1
  exact eta_sq (elem_uJ j4Facts.mat) 1131

end CFSG.Quasithin.H13.S126C
