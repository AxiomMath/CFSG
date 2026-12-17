module

public import Certificates.Data.CFSGNative.Th.Tables
import Mathlib.Algebra.Order.Group.Nat

namespace CFSG.KC.Misc.RuBase
open CFSG.Sporadic.Th.Native

public theorem invT_eq_foldl (n : Nat) (P : Table) :
    invT n P = (List.range' 0 n).foldl
      (fun r i => r.setIfInBounds (P[i]!).toNat (UInt32.ofNat i)) (Array.replicate n 0) := by
  unfold invT
  simp [Id.run]
  rfl

end CFSG.KC.Misc.RuBase
