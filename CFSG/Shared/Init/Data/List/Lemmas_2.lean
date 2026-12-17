module

public import Init.Data.List.BasicAux
import Init.Data.List.Lemmas

namespace CFSG.KC.M22Out

public theorem getD_of_lt {α : Type} {l : List α} {d : α} {i : Nat} (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

end CFSG.KC.M22Out
