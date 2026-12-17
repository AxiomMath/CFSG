module

public import Init.Data.List.BasicAux
import Mathlib.Algebra.Field.ZMod
import Std.Tactic.BVDecide.Normalize.Bool
import Std.Tactic.BVDecide.Normalize.Prop

namespace CFSG.KD.GL33K

public theorem getD_mem' {α : Type} {l : List α} {i : ℕ} (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

end CFSG.KD.GL33K
