module

public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Basic

namespace CFSG.SmithL6.K
open Finset

public theorem card_filter_range (p : Nat → Bool) (n : Nat) :
    ((range n).filter fun x => p x = true).card = (List.range n).countP p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.countP_append, ← ih]
    by_cases h : p n = true
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (fun hm => by
        simp at hm)]
      simp [h]
    · rw [ite_eq_right h]
      simp [h]

end CFSG.SmithL6.K
