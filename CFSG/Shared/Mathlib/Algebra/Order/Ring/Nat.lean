module

public import Init.Data.Array.Basic
public import Init.Data.List.BasicAux
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.List.GetD
import Mathlib.Order.SuccPred.Nat

namespace CFSG

public lemma ggQ2xE7c_getD_eq_getElem' {α : Type} (l : List α) (d : α) (i : ℕ)
    (h : i < l.length) : l.getD i d = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
      cases i with
      | zero => simp
      | succ j =>
          rw [List.getD_cons_succ, List.getElem_cons_succ]
          exact ih j (by simpa using h)

end CFSG

namespace CFSG

public theorem getD_eq_get! (B : Array ℕ) (j : ℕ) : B[j]?.getD 0 = B[j]! := by
  by_cases h : j < B.size
  · simp [h]
  · simp [h]

end CFSG

namespace CFSG

public theorem getElem!_map_of_lt {α β : Type*} [Inhabited α] [Inhabited β] (f : α → β) (A : Array α)
    {j : ℕ} (hj : j < A.size) : (A.map f)[j]! = f A[j]! := by
  rw [getElem!_pos _ j (by simpa using hj), Array.getElem_map, getElem!_pos A j hj]

end CFSG
