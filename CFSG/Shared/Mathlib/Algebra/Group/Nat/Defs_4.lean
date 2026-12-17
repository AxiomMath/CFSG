module

public import Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.KC.U38PG

public theorem shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

end CFSG.KC.U38PG

namespace CFSG.KC.GMS.SC

public theorem shr (x k : Nat) : Nat.shiftRight x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k

end CFSG.KC.GMS.SC
