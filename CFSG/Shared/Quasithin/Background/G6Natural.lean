module

public import CFSG.Quasithin.Background.G6Natural
public import Mathlib.GroupTheory.Nilpotent

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.Quasithin

public theorem fx_inv {m : ℕ} (x : G6.PermMod m) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (fx_mul_self x)

end CFSG.CGT.PushingUpLit.CGT6
