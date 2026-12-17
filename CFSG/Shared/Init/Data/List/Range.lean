module

public import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Range

namespace CFSG

public theorem all_range'_split {f : Nat → Bool} {a m k : Nat} (h1 : (List.range' a m).all f = true)
    (h2 : (List.range' (a + m) k).all f = true) : (List.range' a (m + k)).all f = true := by
  rw [← List.range'_append_1, List.all_append, h1, h2]
  rfl

end CFSG
