module

public import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.TakeDrop

namespace CFSG

public theorem all_split {α : Type} (L : List α) (f : α → Bool) (n : Nat) :
    L.all f = ((L.take n).all f && (L.drop n).all f) := by
  rw [← List.all_append, List.take_append_drop]

end CFSG
