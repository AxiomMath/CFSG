module

public import CFSG.Monster.B.Short.ShortStab
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Monster.B.Cbar.LocalE

namespace CFSG.Monster.B.CTIB
open CFSG.Monster
open CFSG.Monster.Griess
open CFSG.Monster.SpinLattice
open CFSG.Monster.Spin
open CFSG.Monster.B
open CFSG.Monster.B.Short

public theorem conj_eq_zQ_pow (a b : Q) :
    a⁻¹ * b * a = zQ ^ (bL (phi0 (coordOf a)) (phi0 (coordOf b))).val * b :=
  inv_mul_mul_eq_pow_val (commute_iff_bL a b) ((phi0_coordOf_eq_zero_iff _).1 (phi0_conj_mul_inv a b))

end CFSG.Monster.B.CTIB
