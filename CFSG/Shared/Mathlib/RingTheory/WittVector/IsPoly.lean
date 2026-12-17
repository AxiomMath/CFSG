module

public import Init.Data.Array.Basic
import Batteries.Data.ByteArray
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar

namespace CFSG.YGroups.DCE.BigOmega

public theorem getElem!_map_lt {α β : Type} [Inhabited α] [Inhabited β] {a : Array α} {f : α → β}
    {k : ℕ} (hk : k < a.size) : (a.map f)[k]! = f a[k]! := by
  rw [getElem!_pos (a.map f) k (by simpa using hk), Array.getElem_map, getElem!_pos a k hk]

end CFSG.YGroups.DCE.BigOmega
