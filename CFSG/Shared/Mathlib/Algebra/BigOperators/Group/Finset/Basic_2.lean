module

public import CFSG.Certificates.Kernel.Lie.CT.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CFSG.KC.GmsPath
open CFSG.KLie.CT
open Finset

public theorem sumN_eq (n : Nat) (f : Nat → Nat) : sumN n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f n + sumN n f = _
    rw [ih, Finset.sum_range_succ, Nat.add_comm]

end CFSG.KC.GmsPath
