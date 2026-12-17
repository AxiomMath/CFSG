module

public import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Finset

namespace CFSG.HardMathSupport.RichardWeiss.ExceptionalClosure.AutSym
open Equiv
open Equiv.Perm
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
public theorem not_commute_swap {p q r : α} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ Commute (swap p q) (swap p r) := by
  intro h
  have := congrArg (fun f : Perm α => f r) (show swap p q * swap p r = swap p r * swap p q from h)
  simp only [Perm.mul_apply, swap_apply_right, swap_apply_left] at this
  rw [swap_apply_of_ne_of_ne (Ne.symm hpr) (Ne.symm hqr)] at this
  rw [swap_apply_right] at this
  exact hpq (by simpa using this.symm)

end CFSG.HardMathSupport.RichardWeiss.ExceptionalClosure.AutSym
