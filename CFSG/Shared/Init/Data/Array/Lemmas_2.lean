module

public import Init.GetElem
import Init.Data.Array.Lemmas

namespace CFSG

public theorem get!_push_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {i : Nat}
    (hi : i < a.size) : (a.push x)[i]! = a[i]! := by
  simp [getElem!_def, Array.getElem?_push, hi, Nat.ne_of_lt hi]

end CFSG
