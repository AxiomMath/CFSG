module

public import Init.Data.List.Basic
import Mathlib.Algebra.Group.Nat.Units
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Char
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring.RingNF
import Std.Data.HashMap.Lemmas

namespace CFSG

public theorem all_range_congr {N : ℕ} {f g : ℕ → Bool} (h : ∀ v < N, f v = g v) :
    (List.range N).all f = (List.range N).all g := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall₂_congr fun v hv => by rw [h v (List.mem_range.1 hv)]

end CFSG
