module

public import Certificates.Data.CFSGNative.HS.SmallF2
public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

namespace CFSG.Sporadic.Co1.Module.Odd
open CFSG.Sporadic.SmallF2
open CFSG.Sporadic.SmallF2.Native

public theorem _root_.CFSG.KC.Co1Orb.vecMulN_lt24 (R : Array ℕ) (hR : ∀ j : ℕ, R[j]?.getD 0 < 2 ^ 24) (v : ℕ) :
    vecMulN 24 R v < 2 ^ 24 := by
  have key : ∀ (m acc : ℕ), acc < 2 ^ 24 →
      (List.range m).foldl (fun acc j => if v.testBit j then acc ^^^ (R[j]?.getD 0) else acc)
        acc < 2 ^ 24 := by
    intro m
    induction m with
    | zero => intro acc h; simpa using h
    | succ m ih =>
      intro acc h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have := ih acc h
      split_ifs
      · exact Nat.xor_lt_two_pow this (hR m)
      · exact this
  exact key 24 0 (by norm_num)

end CFSG.Sporadic.Co1.Module.Odd
