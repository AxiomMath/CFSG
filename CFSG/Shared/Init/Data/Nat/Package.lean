module

public import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Array.Lemmas
import Init.Data.Bool
import Init.Data.Nat.Order
import Init.Data.Nat.Package

namespace CFSG.KC.NatBuckets

public theorem beqN (a b : Nat) : (a == b) = Nat.beq a b := by
  cases h : Nat.beq a b
  · have : a ≠ b := fun e => by rw [e, Nat.beq_refl] at h; exact Bool.noConfusion h
    simpa using this
  · simpa using Nat.eq_of_beq_eq_true h

end CFSG.KC.NatBuckets

namespace Certificates.GilmanCensusK

public theorem arr_beq_toList (a b : Array Nat) : (a == b) = (a.toList == b.toList) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Array.toList_inj]

end Certificates.GilmanCensusK
