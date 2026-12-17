module

public import CFSG.Certificates.Kernel.Enum.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CFSG.Certificates.Kernel.Spor.PK.Basic
import CFSG.Mathlib.Algebra.CharP.Two
import CFSG.Mathlib.Algebra.GroupWithZero.Nat

namespace CFSG.KS.SporSch.Orb
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.PK

public theorem foldN_add (n : Nat) (g : Nat → Nat) :
    foldN n (fun j s => Nat.add s (g j)) 0 = ∑ j ∈ Finset.range n, g j := by
  rw [foldN_eq, foldr_addV, list_sum_range, Nat.zero_add]

end CFSG.KS.SporSch.Orb
