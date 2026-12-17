module
public import Init.Core
public import Init.Data.Array.Basic
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.BasicAux
public import Init.Data.List.Lemmas
public import Init.Data.List.Range
public import Init.Data.List.TakeDrop
public import Init.Data.Option.Basic
public import Init.Data.Option.Lemmas
public import Init.GetElem
public import Init.SimpLemmas
import CFSG.Shared.Init.Data.List.Lemmas


/-!
# Supplementary lemmas for `Init.Data.List.BasicAux`

Lemmas about notions from `Init.Data.List.BasicAux` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem arr_get (l : List Nat) (i : Nat) : l.toArray[i]! = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem arr_get! (a : Array (Array Nat)) (j : Nat) : a[j]! = a.toList.getD j #[] := by
  cases a
  simp [List.getD_eq_getElem?_getD]
  rfl

theorem arr_getD {α : Type} [Inhabited α] (a : Array α) (i : Nat) :
    a[i]! = a.toList.getD i default := by
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, getElem!_def]
  cases a[i]? <;> rfl

theorem arr_getElem!_eq_getD (bs : List Nat) (m : Nat) : (⟨bs⟩ : Array Nat)[m]! = bs.getD m 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem get!_nat (a : Array Nat) (k : Nat) : a[k]! = a.toList.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, getElem!_def]
  cases a[k]? <;> rfl

theorem getD_arr (a : Array Nat) (i : Nat) : a.getD i 0 = a.toList.getD i 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_drop (l : List Nat) (a r : Nat) : (l.drop a).getD r 0 = l.getD (a + r) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_lt {α : Type} (l : List α) (d : α) {i : Nat} (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem getD_lt_of {l : List Nat} {N : Nat} (hl : ∀ b ∈ l, b < N) (hN : 0 < N) (u : Nat) :
    l.getD u 0 < N := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[u]? with
  | none => exact hN
  | some b => exact hl b (List.mem_of_getElem? e)

theorem getD_map0 {f : Nat → Nat} (hf0 : f 0 = 0) (l : List Nat) (k : Nat) :
    (l.map f).getD k 0 = f (l.getD k 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [hf0]

theorem getD_map_list {α β : Type} (f : α → β) (d : α) :
    ∀ (l : List α) (n : Nat), (l.map f).getD n (f d) = f (l.getD n d)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => getD_map_list f d l n

theorem getD_map_lt (f : Nat → Nat) {L : List Nat} {i : Nat} (h : i < L.length) :
    (L.map f).getD i 0 = f (L.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]

theorem getD_map_of_lt {α β : Type} (f : α → β) {l : List α} (d : α) (d' : β) {j : Nat}
    (h : j < l.length) : (l.map f).getD j d' = f (l.getD j d) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_mem {L : List Nat} {i : Nat} (hi : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem getD_take {α : Type} (l : List α) {n r : Nat} (hr : r < n) (d : α) :
    (l.take n).getD r d = l.getD r d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hr, ite_true]

theorem getD_toArray {G : Type} (L : List G) (i : Nat) (d : G) : L.toArray.getD i d = L.getD i d := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_toList (a : Array Nat) (i : Nat) : a.toList.getD i 0 = a[i]! := by
  rw [List.getD_eq_getElem?_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_toList]
  rfl

theorem getD_toList' {α : Type} (A : Array α) (i : Nat) (d : α) : A.getD i d = A.toList.getD i d := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

theorem getElem!_getD {α : Type} [Inhabited α] (l : List α) (i : Nat) : l[i]! = l.getD i default := by
  simp [List.getD_eq_getElem?_getD]

theorem mem_getD {α : Type} {l : List α} {a : α} (d : α) (h : a ∈ l) : ∃ i < l.length, l.getD i d = a := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
  exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, hi, e]⟩

theorem wk_getD_map {n k : Nat} (f : Nat → Nat) (hk : k < n) :
    ((List.range n).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

section

theorem exists_getD {l : List Nat} {p : Nat} (h : p ∈ l) :
    ∃ i, ∃ _ : i < l.length, l.getD i 0 = p := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
  exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, hi, e]⟩

theorem getD_eq_getK (l : List Nat) {k : Nat} (hk : k < l.length) : l.getD k 0 = l[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem getD_map_cast (y : List Nat) (j : Nat) :
    (y.map (fun u : Nat => (u : Int))).getD j 0 = ((y.getD j 0 : Nat) : Int) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases y[j]? <;> rfl

theorem getD_of_drop_eq_cons {reps : List Nat} {k a : Nat} {l : List Nat}
    (h : reps.drop k = a :: l) : k < reps.length ∧ reps.getD k 0 = a ∧ reps.drop (k + 1) = l := by
  have hk : k < reps.length := by
    rcases Nat.lt_or_ge k reps.length with hk | hk
    · exact hk
    · rw [List.drop_of_length_le hk] at h
      cases h
  rw [List.drop_eq_getElem_cons hk] at h
  obtain ⟨h1, h2⟩ := List.cons.inj h
  refine ⟨hk, ?_, h2⟩
  simp [List.getD_eq_getElem?_getD, hk, h1]

theorem getD_rangeR {α : Type} {m k : Nat} (hk : k < m) (g : Nat → α) (d : α) :
    ((List.range m).map g).getD k d = g k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem getElem!_toArray_nat {L : List Nat} {i : Nat} : L.toArray[i]! = L.getD i 0 := by
  by_cases hi : i < L.length
  · simp [hi]
  · simp [hi]

theorem list_get (l : List Nat) (j : Nat) : l[j]! = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD]
  first
    | exact getElem!_def _ _

theorem mth_arr_get (a : Array Nat) {i : Nat} (h : i < a.size) :
    a[i]! = a.toList.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, h]

end

end CFSG

end

namespace CFSG.KS.PCC

end CFSG.KS.PCC

namespace CFSG.KC.M24G

public theorem getD_mem_of_lt {α : Type} [Inhabited α] {L : List α} {j : Nat} (hj : j < L.length) :
    L.getD j default ∈ L := by
  rw [Mtx.getD_of_lt _ hj]
  exact List.getElem_mem hj

end CFSG.KC.M24G
