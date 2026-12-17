module
public import Init.Core
public import Init.Data.Array.Basic
public import Init.Data.Array.Lemmas
public import Init.Data.Cast
public import Init.Data.Char.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.TakeDrop
public import Init.Data.List.Range
public import Init.Data.Nat.Basic
public import Init.GetElem
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas


/-!
# Supplementary lemmas for `Init.GetElem`

Lemmas about notions from `Init.GetElem` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem arr2_get0 {α : Type} [Inhabited α] (a b : α) : (#[a, b] : Array α)[0]! = a := rfl

theorem arr2_get1 {α : Type} [Inhabited α] (a b : α) : (#[a, b] : Array α)[1]! = b := rfl

theorem arr4_get0 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[0]! = a := rfl

theorem arr4_get1 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[1]! = b := rfl

theorem arr4_get2 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[2]! = c := rfl

theorem arr4_get3 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[3]! = d := rfl

theorem arr_eq_of_get {n : Nat} {t u : Array Nat} (ht : t.size = n) (hu : u.size = n)
    (h : ∀ x < n, t[x]! = u[x]!) : t = u := by
  apply Array.ext
  · rw [ht, hu]
  · intro i h1 h2
    rw [← getElem!_pos t i h1, ← getElem!_pos u i h2]
    exact h i (by omega)

theorem arr_ext! {a b : Array Nat} (hs : a.size = b.size) (h : ∀ l < a.size, a[l]! = b[l]!) :
    a = b := by
  refine Array.ext hs fun l h1 h2 => ?_
  have := h l h1
  rwa [getElem!_pos a l h1, getElem!_pos b l h2] at this

theorem arr_get' (p : Nat → Nat) {m y : Nat} (hy : y < m) :
    ((List.range m).map p).toArray[y]! = p y := by
  rw [getElem!_pos _ y (by simpa using hy)]
  simp

theorem arr_get_toList (A : Array Nat) (n : Nat) : A[n]! = A.toList[n]! := Array.getElem!_toList.symm

theorem get!_push_eq {α : Type} [Inhabited α] (a : Array α) (x : α) : (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

theorem get3_0 {α : Type} [Inhabited α] (x y z : α) : #[x, y, z][0]! = x := rfl

theorem get3_1 {α : Type} [Inhabited α] (x y z : α) : #[x, y, z][1]! = y := rfl

theorem get3_2 {α : Type} [Inhabited α] (x y z : α) : #[x, y, z][2]! = z := rfl

theorem getElem!_four {α : Type} [Inhabited α] (a b c d : α) :
    #[a, b, c, d][0]! = a ∧ #[a, b, c, d][1]! = b ∧ #[a, b, c, d][2]! = c ∧
      #[a, b, c, d][3]! = d :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem getElem!_mem {α : Type} [Inhabited α] {a : Array α} {k : Nat} (hk : k < a.size) :
    a[k]! ∈ a.toList := by
  rw [getElem!_pos a k hk]
  exact Array.getElem_mem_toList hk

theorem mem_toList_get {a : Array Nat} {i : Nat} (hi : i < a.size) : a[i]! ∈ a.toList := by
  rw [getElem!_pos a i hi]
  exact Array.getElem_mem_toList hi

theorem rangeArr_get {p : Nat → Nat} {m y : Nat} (hy : y < m) :
    ((List.range m).map p).toArray[y]! = p y := by
  rw [getElem!_pos _ y (by simpa using hy)]
  simp

theorem singleton_get {α : Type} [Inhabited α] (x : α) : (#[x] : Array α)[0]! = x := rfl

theorem toArray_getElem! {α : Type} [Inhabited α] (l : List α) {i : Nat} (h : i < l.length) :
    l.toArray[i]! = l[i] := by
  rw [getElem!_pos l.toArray i (by simpa using h)]
  simp

theorem toArray_map_get {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (l : List α)
    {h : Nat} (hh : h < l.length) : (l.map f).toArray[h]! = f l[h]! := by
  rw [getElem!_pos _ h (by simpa using hh), getElem!_pos l h hh]
  simp

section

theorem array_eq_of_getElem!_eq {a b : Array Nat} (ha : a.size = 128) (hb : b.size = 128)
    (h : ∀ i < 128, a[i]! = b[i]!) : a = b := by
  refine Array.ext (ha.trans hb.symm) fun i h1 h2 => ?_
  have := h i (ha ▸ h1)
  rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

theorem get!_range_map {α : Type} [Inhabited α] (f : Nat → α) {m n : Nat} (hn : n < m) :
    (((List.range m).map f).toArray)[n]! = f n := by
  rw [getElem!_pos _ n (by simp [hn])]
  simp

theorem getD_append_left3 {pre X : List Nat} {n : Nat} (h : n < pre.length) :
    (pre ++ X)[n]?.getD 0 = pre[n]?.getD 0 := by
  rw [List.getElem?_append_left h]

theorem getElem!_drop (cs : List Char) (m k : Nat) : (cs.drop m)[k]! = cs[m + k]! := by
  simp only [getElem!_def, List.getElem?_drop]

theorem get_push (xs : Array Nat) (x : Nat) {i : Nat} (h : i < xs.size) :
    (xs.push x)[i]! = xs[i]! := by
  rw [getElem!_pos (xs.push x) i (by rw [Array.size_push]; omega), getElem!_pos xs i h,
    Array.getElem_push_lt h]

theorem o73_map_toArray_get {α β : Type} [Inhabited β] (f : α → β) (L : List α) {c : Nat}
    (hc : c < L.length) : (L.map f).toArray[c]! = f L[c] := by
  rw [getElem!_pos _ _ (by simpa using hc)]
  simp

end

end CFSG

end

namespace CFSG.KC.Co2R3.Snd

public theorem getPushEq (xs : Array Nat) (x : Nat) : (xs.push x)[xs.size]! = x := by
  rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_eq]

end CFSG.KC.Co2R3.Snd

namespace CFSG.KS.Bfs

public theorem forIn_yield {α β : Type} (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (g : β → α → β) (h : ∀ a b, f a b = ForInStep.yield (g b a)) :
    forIn l init f = (l.foldl g init : β) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h]
    exact ih _

end CFSG.KS.Bfs
