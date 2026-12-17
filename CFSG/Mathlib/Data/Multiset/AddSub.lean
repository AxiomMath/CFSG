module

public import Init.Core
public import Init.Data.Bool
public import Init.Data.List.Basic
public import Init.Data.List.BasicAux
public import Init.Data.List.Lemmas
public import Init.Data.Zero
public import Init.GetElem
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Order.SuccPred.Nat

/-!
# Supplementary lemmas for `Mathlib.Data.Multiset.AddSub`

Lemmas about notions from `Mathlib.Data.Multiset.AddSub` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem ggK1Abl_filter_cons (m : List ℕ) :
    Multiset.ofList (m.filter (fun x => decide (x ≠ 0))) =
      (if m.getD 0 0 ≠ 0 then ({m.getD 0 0} : Multiset ℕ) else 0) +
        Multiset.ofList (m.tail.filter (fun x => decide (x ≠ 0))) := by
  cases m with
  | nil => simp
  | cons a t =>
    rw [List.filter_cons]
    by_cases ha : a = 0
    · simp [ha, List.getD]
    · simp [ha, List.getD]

end CFSG
