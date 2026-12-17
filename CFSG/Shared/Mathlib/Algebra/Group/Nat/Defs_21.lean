module

public import CFSG.Certificates.Kernel.Lie.CT.Core
import CFSG.Init.Prelude
import Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.KC.O8.OrthPf
open CFSG.KLie.CT

public theorem sumN_ind (n : Nat) (p : Nat → Bool) :
    sumN n (fun z => nIf(p z, nat_lit 1, nat_lit 0)) = ((List.range n).filter p).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change nIf(p n, nat_lit 1, nat_lit 0) + sumN n _ = _
    rw [ih, List.range_succ, List.filter_append, List.length_append, CFSG.nIf_eq]
    cases h : p n <;> simp [h, Nat.add_comm]

end CFSG.KC.O8.OrthPf
