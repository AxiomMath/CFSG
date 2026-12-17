module

public import Init.Data.Array.Basic
import Mathlib.Order.SuccPred.Nat

namespace CFSG.KC.SuzOut

public theorem push_get_lt {T : Array (Array Nat)} {g : Array Nat} {i : Nat} (hi : i < T.size) :
    (T.push g)[i]! = T[i]! := by
  rw [getElem!_pos (T.push g) i (by simp; omega), getElem!_pos T i hi, Array.getElem_push_lt]

end CFSG.KC.SuzOut
