module

public import Certificates.Data.CFSGNative.Ly.Pack
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.NormNum.Ineq

namespace CFSG.KS.SporSch.LySvM
open CFSG.Sporadic.Ly.Native

public theorem keyDigit_lt (K : ByteArray) (p : Nat) : keyDigit K p < 5 := by
  unfold keyDigit
  exact Nat.mod_lt _ (by norm_num)

end CFSG.KS.SporSch.LySvM
