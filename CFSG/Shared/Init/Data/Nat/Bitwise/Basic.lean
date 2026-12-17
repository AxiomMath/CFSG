module

public import Init.Data.Nat.Bitwise.Basic

namespace CFSG.KC.FzUT

public theorem shr6 (x : Nat) : x >>> 6 = x / 64 := by
  rw [Nat.shiftRight_eq_div_pow]

end CFSG.KC.FzUT
