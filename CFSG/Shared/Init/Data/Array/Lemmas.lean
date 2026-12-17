module

public import Init.Data.Array.Basic
public import Init.Data.List.BasicAux
import Init.Data.Array.Lemmas

namespace CFSG.KS.SporSch.LyM

public theorem _root_.CFSG.GF2Type.SmithTypeE.LMod.collAux_ofFn_get {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) {i : Nat} (h : i < n) :
    (Array.ofFn f)[i]! = f ⟨i, h⟩ := by
  rw [getElem!_pos (Array.ofFn f) i (by simpa using h), Array.getElem_ofFn]

end CFSG.KS.SporSch.LyM

namespace CFSG.KS.BfsReplay

public theorem push_eq {α : Type} [Inhabited α] {a : Array α} {x : α} : (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp), Array.getElem_push_eq]

end CFSG.KS.BfsReplay

namespace CFSG.KS.Raw

public theorem _root_.CFSG.KS.SporSch.RuOrbKS.push_atR {α : Type} [Inhabited α] {xs : Array α} {x : α} {i : Nat} (h : i = xs.size) :
    (xs.push x)[i]! = x := by
  subst h
  rw [getElem!_pos _ _ (by simp)]
  exact Array.getElem_push_eq

end CFSG.KS.Raw

namespace CFSG.KC.LQT.BW.Pf

public theorem arr_getN (A : Array Nat) (i : Nat) : A[i]! = A.toList.getD i 0 := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
    List.getD_eq_getElem?_getD]
  rfl

end CFSG.KC.LQT.BW.Pf

namespace CFSG.KC.SLOm

public theorem getElem!_eq_getD' (a : Array (Array Nat)) (l : Nat) : a[l]! = a.getD l #[] := by
  rw [Array.getElem!_eq_getD]
  rfl

end CFSG.KC.SLOm

namespace CFSG.KC.M24G
variable {α : Type} {β : Type} [Inhabited α] [Inhabited β]

public theorem map_get! {f : α → β} {a : Array α} {i : Nat} (hi : i < a.size) :
    (a.map f)[i]! = f a[i]! := by
  rw [getElem!_pos (a.map f) i (by simpa using hi), Array.getElem_map, getElem!_pos a i hi]

end CFSG.KC.M24G

namespace CFSG.KS.Fi22LH

public theorem size_set! {α : Type} (xs : Array α) (i : Nat) (v : α) : (xs.set! i v).size = xs.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

end CFSG.KS.Fi22LH

namespace CFSG.KS.Prim77

public theorem getD_of_lt {d : Array Nat} {i : Nat} (h : i < d.size) : d.getD i 0 = d[i] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  rfl

end CFSG.KS.Prim77

namespace CFSG.KS.PK

public theorem getElem!_range_of_lt {n t : Nat} (ht : t < n) : (Array.range n)[t]! = t := by
  rw [getElem!_pos _ t (by simpa using ht)]
  simp

end CFSG.KS.PK
