module

public import Init.Data.Char.Basic
public import Init.Data.List.BasicAux
import Init.Data.List.Lemmas

namespace CFSG.KS.SporSch.LyTxt

public theorem filter_digits {ds : List Char} (hd : ∀ c ∈ ds, c.isDigit = true) :
    ds.filter (· != '_') = ds := by
  refine List.filter_eq_self.2 fun c hc => ?_
  have h := hd c hc
  have : c ≠ '_' := by
    rintro rfl
    exact absurd h (by decide)
  simpa using this

end CFSG.KS.SporSch.LyTxt

namespace CFSG.KC.U6Three

public theorem getD_ge {α : Type} {l : List α} {i : Nat} {a : α} (h : l.length ≤ i) :
    l.getD i a = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

end CFSG.KC.U6Three

namespace CFSG.KC.U6Three

public theorem getD_lt {α : Type} {l : List α} {i : Nat} {a : α} (h : i < l.length) :
    l.getD i a = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

end CFSG.KC.U6Three

namespace CFSG.KC.Mtx

public theorem getD_of_lt {α : Type} {l : List α} {i : Nat} (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

end CFSG.KC.Mtx

namespace CFSG.KC.M24G

public theorem getD_of_lt {α : Type} (L : List α) (i : Nat) (d : α) (h : i < L.length) :
    L.getD i d = L[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

end CFSG.KC.M24G

namespace CFSG.SmithE.K

public theorem getD_succ (l : List Nat) (r : Nat) : l.getD (r + 1) 0 = l.tail.getD r 0 := by
  cases l <;> simp

end CFSG.SmithE.K

namespace CFSG

public theorem toArray_get! {α : Type} [Inhabited α] (l : List α) (i : Nat) :
    l.toArray[i]! = l.getD i default := by
  rw [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]

end CFSG

namespace CFSG.KC.CF23L34

public theorem getD_lt {α : Type} {R : List α} {i : Nat} (h : i < R.length) (d : α) :
    R.getD i d = R[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

end CFSG.KC.CF23L34

namespace CFSG

public theorem all_mapL {α β : Type} {l : List α} {f : α → β} {p : β → Bool} {q : α → Bool}
    (h : ∀ a ∈ l, p (f a) = q a) : (l.map f).all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.all_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

end CFSG

namespace CFSG.KTabPack

public theorem any_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.any_cons, List.any_cons, h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

end CFSG.KTabPack
