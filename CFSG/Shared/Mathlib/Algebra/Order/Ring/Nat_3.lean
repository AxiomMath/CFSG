module

public import Certificates.Data.CFSGNative.Th.Tables
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Order.SuccPred.Nat

namespace CFSG.KC.VecK
open CFSG.Sporadic.Th.Native

public theorem ap_push_eq (a : Table) (x : UInt32) : ap (a.push x) a.size = x.toNat := by
  unfold ap
  rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq]

end CFSG.KC.VecK
