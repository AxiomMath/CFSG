module

public import Certificates.Data.CFSGNative.Th.Tables
import Mathlib.Order.SuccPred.Nat

namespace CFSG.KC.VecK
open CFSG.Sporadic.Th.Native

public theorem ap_push_lt {a : Table} {x : UInt32} {k : Nat} (hk : k < a.size) :
    ap (a.push x) k = ap a k := by
  unfold ap
  rw [getElem!_pos _ k (by simp; omega), Array.getElem_push_lt hk, getElem!_pos a k hk]

end CFSG.KC.VecK
