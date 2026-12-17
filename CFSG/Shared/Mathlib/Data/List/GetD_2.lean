module

public import Init.Data.List.BasicAux
import Mathlib.Data.List.GetD

namespace CFSG.Sporadic.Bridge.J2

public theorem getD_map_lt {α β : Type*} (f : α → β) {l : List α} {n : ℕ} (d : β) (d' : α)
    (h : n < l.length) : (l.map f).getD n d = f (l.getD n d') := by
  rw [List.getD_eq_getElem (l.map f) d (by simpa using h), List.getElem_map,
    List.getD_eq_getElem l d' h]

end CFSG.Sporadic.Bridge.J2

namespace CFSG

public theorem q125m_mem_getD {α : Type} {l : List α} {d : α} {k : ℕ} (hk : k < l.length) : l.getD k d ∈ l := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem _

end CFSG

namespace CFSG.KC.Co2SmithS

public theorem getD_map {α β : Type} (f : α → β) {l : List α} {i : Nat} (d : α) (e : β)
    (hi : i < l.length) : (l.map f).getD i e = f (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]

end CFSG.KC.Co2SmithS
