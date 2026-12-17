module

public import Certificates.Data.Kernel.SporSch.Co1VOrb
public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

namespace CFSG.KS.SporSch.VOrb

public theorem ptK_lt (T : Nat → Nat) (k : Nat) : ptK T k < 2 ^ 24 :=
  lt_of_le_of_lt (Nat.and_le_right (n := recK T k) (m := 16777215)) (by norm_num)

end CFSG.KS.SporSch.VOrb
