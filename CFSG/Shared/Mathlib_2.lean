module

public import Init.Data.Array.Set
public import Init.GetElem
import Certificates.Data.CFSGNative.Th.Certificate
import Mathlib

namespace CFSG.Sporadic.Th

public theorem getElem!_set! {α : Type*} [Inhabited α] (a : Array α) (k r : ℕ) (v : α)
    (hr : r < a.size) : (a.set! k v)[r]! = if k = r then v else a[r]! := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos (a.setIfInBounds k v) r (by simpa using hr),
    Array.getElem_setIfInBounds hr, getElem!_pos a r hr]

end CFSG.Sporadic.Th
