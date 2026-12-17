module

public import Init.GetElem
import CFSG.Init.GetElem
import Mathlib.Data.Finset.Card
import Std.Data.HashMap.Lemmas

namespace CFSG.KC.Bfs
variable {α : Type} [Inhabited α]

public theorem push_get_of_eq (a : Array α) (x : α) {n : ℕ} (h : a.size = n) : (a.push x)[n]! = x := by
  subst h
  exact get!_push_eq a x

end CFSG.KC.Bfs
