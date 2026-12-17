module
public import Init.Core
public import Init.Data.Array.Basic
public import Init.Data.Array.Lemmas
public import Init.Data.Array.Set
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.GetElem
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas


/-!
# Supplementary lemmas for `Init.Data.Array.Basic`

Lemmas about notions from `Init.Data.Array.Basic` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem arr_map_get! {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (a : Array α) {i : Nat}
    (h : i < a.size) : (a.map f)[i]! = f a[i]! := by
  rw [getElem!_pos (a.map f) i (by simpa using h), Array.getElem_map, getElem!_pos a i h]

theorem fold_other (f : Nat → Nat) (p : Nat) :
    ∀ (L : List Nat) (t : Array Nat), (∀ j ∈ L, f j ≠ p) →
      (L.foldl (fun t i => t.set! (f i) i) t)[p]! = t[p]!
  | [], _, _ => rfl
  | x :: L, t, h => by
    rw [List.foldl_cons, fold_other f p L _ (fun j hj => h j (List.mem_cons_of_mem x hj))]
    have hx := h x List.mem_cons_self
    simp [Array.set!_eq_setIfInBounds, getElem!_def, hx]

theorem getElem!_map_g {α β : Type} [Inhabited α] [Inhabited β] {A : Array α} (f : α → β) {i : Nat}
    (hi : i < A.size) : (A.map f)[i]! = f A[i]! := by
  rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map, getElem!_pos _ i hi]

theorem getElem!_map_lt {α β : Type} [Inhabited α] [Inhabited β] (a : Array α) (f : α → β) {i : Nat}
    (hi : i < a.size) : (a.map f)[i]! = f a[i]! := by
  rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map, getElem!_pos a i hi]

theorem getElem!_map_range {β : Type} [Inhabited β] (f : Nat → β) {n i : Nat} (hi : i < n) :
    ((Array.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ _ (by simp [hi])]
  simp

theorem get_set! {par : Array Nat} {j i v : Nat} (hj : j < par.size) :
    (par.set! j v)[i]! = if j = i then v else par[i]! := by
  by_cases e : j = i
  · subst e
    rw [ite_eq_left rfl, Array.getElem!_set!_self _ _ _ hj]
  · rw [ite_eq_right e, Array.getElem!_set!_ne _ _ _ _ e]

theorem lit3_0 (a b c : Array Nat) : (#[a, b, c] : Array (Array Nat))[0]! = a := rfl

theorem lit3_1 (a b c : Array Nat) : (#[a, b, c] : Array (Array Nat))[1]! = b := rfl

theorem lit3_2 (a b c : Array Nat) : (#[a, b, c] : Array (Array Nat))[2]! = c := rfl

theorem map_get! {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) {a : Array α} {i : Nat}
    (h : i < a.size) : (a.map f)[i]! = f a[i]! := by
  rw [getElem!_pos _ i (by simpa using h), Array.getElem_map, getElem!_pos a i h]

theorem map_getElem! {f : Array Nat → Array Nat} {g : Array (Array Nat)} {j : Nat} (hj : j < g.size) :
    (g.map f)[j]! = f g[j]! := by
  rw [getElem!_pos _ j (by simpa using hj), Array.getElem_map, getElem!_pos g j hj]

theorem mem_toList_of_lt {a : Array (Array Nat)} {i : Nat} (h : i < a.size) : a[i]! ∈ a.toList := by
  rw [getElem!_pos a i h, Array.mem_toList_iff]
  exact Array.getElem_mem h

theorem ofFnGet {n x : Nat} {f : Nat → Nat} (hx : x < n) :
    (Array.ofFn (n := n) fun i => f i.val)[x]! = f x := by
  rw [getElem!_pos _ x (by simpa using hx), Array.getElem_ofFn]

theorem ofFnH_get {β : Type} [Inhabited β] {cnt i : Nat} (f : Nat → β) (hi : i < cnt) :
    (Array.ofFn (n := cnt) fun j => f j.val)[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]

theorem set!_get' {α : Type} [Inhabited α] {a : Array α} {y z : Nat} {v : α}
    (hz : z < a.size) : (a.set! y v)[z]! = if y = z then v else a[z]! := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos (a.setIfInBounds y v) z (by simp; omega),
    Array.getElem_setIfInBounds hz, getElem!_pos a z hz]

theorem set_self {a : Array Nat} {i v : Nat} (h : i < a.size) : (a.set! i v)[i]! = v :=
  Array.getElem!_set!_self a i v h

theorem toArray_map_get' {f : List Int → Array Nat} {L : List (List Int)} {i : Nat}
    (hi : i < L.length) : (L.map f).toArray[i]! = f L[i]! := by
  rw [getElem!_pos _ i (by simpa using hi), getElem!_pos L i hi]
  simp

section

theorem ctr_eq_ofFn {β : Type} [Inhabited β] (a : Array β) (f : Nat → β) (N : Nat)
    (hs : a.size = N) (h : ∀ i < N, a[i]! = f i) : a = Array.ofFn (n := N) fun i => f i.val := by
  apply Array.ext
  · rw [hs, Array.size_ofFn]
  · intro i h1 h2
    rw [Array.getElem_ofFn, ← h i (by omega), getElem!_pos a i h1]

theorem getElem!_ofFn_nat' {α : Type} [Inhabited α] {n k : Nat} {f : Fin n → α} (h : k < n) :
    (Array.ofFn (n := n) f)[k]! = f ⟨k, h⟩ := by
  rw [getElem!_pos _ k (by simpa using h), Array.getElem_ofFn]

theorem osGetSet {xs : Array Nat} {i j : Nat} (_hi : i < xs.size) (hj : j < xs.size)
    (v : Nat) : (xs.set! i v)[j]! = if i = j then v else xs[j]! := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos _ j (by rw [Array.size_setIfInBounds]; exact hj)]
  by_cases e : i = j
  · subst e
    rw [ite_eq_left rfl, Array.getElem_setIfInBounds_self]
  · rw [ite_eq_right e, Array.getElem_setIfInBounds_ne hj e, getElem!_pos xs j hj]

theorem replicate_getG {α : Type} [Inhabited α] {S i : Nat} {v : α} (h : i < S) :
    (Array.replicate S v)[i]! = v := by
  rw [getElem!_pos _ i (by simpa using h), Array.getElem_replicate]

end

end CFSG
