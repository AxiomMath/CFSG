module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.List.GetD
public import Mathlib.Order.SuccPred.Nat

/-!
# Supplementary lemmas about arrays

Lemmas about arrays that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem append_get_right7256 {a b : Array (Array ℕ)} {j : ℕ} (h1 : a.size ≤ j)
    (h2 : j < a.size + b.size) : (a ++ b)[j]! = b[j - a.size]! := by
  rw [getElem!_pos _ j (by simp; omega), Array.getElem_append_right h1,
    getElem!_pos b _ (by omega)]

theorem arr3_get {α : Type*} [Inhabited α] (a b c : α) :
    (#[a, b, c] : Array α)[0]! = a ∧ (#[a, b, c] : Array α)[1]! = b ∧
      (#[a, b, c] : Array α)[2]! = c := ⟨rfl, rfl, rfl⟩

theorem arr_ext {a b : Array ℕ} {n : ℕ} (ha : a.size = n) (hb : b.size = n)
    (h : ∀ k < n, a[k]! = b[k]!) : a = b :=
  Array.ext (ha.trans hb.symm) fun k hk hk' => by
    have := h k (ha ▸ hk)
    rwa [getElem!_pos a k hk, getElem!_pos b k hk'] at this

theorem arr_getElem!_append_left {α : Type*} [Inhabited α] (a b : Array α) {j : ℕ}
    (hj : j < a.size) : (a ++ b)[j]! = a[j]! := by
  rw [getElem!_pos _ j (by simp; omega), getElem!_pos a j hj, Array.getElem_append_left hj]

theorem arr_getElem!_push_lt {α : Type*} [Inhabited α] (xs : Array α) (x : α) {i : ℕ}
    (h : i < xs.size) : (xs.push x)[i]! = xs[i]! := by
  rw [getElem!_pos (xs.push x) i (by simp; omega), getElem!_pos xs i h, Array.getElem_push_lt h]

theorem bangA (a : Array ℕ) (n : ℕ) : a[n]! = a.getD n 0 := by
  rw [Array.getD_eq_getD_getElem?, getElem!_def]
  cases a[n]? <;> rfl

theorem collAux_extract_get {R : Array Nat} {m i : Nat} (hm : m ≤ R.size) (hi : i < m) :
    (R.extract 0 m)[i]! = R[i]! := by
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos R i (by omega), Array.getElem_extract]
  simp only [Nat.zero_add]

theorem dig4_ext {A B : Array ℕ} (hA : A.size = 6) (hB : B.size = 6)
    (h : ∀ i < 6, A.getD i 0 = B.getD i 0) : A = B := by
  apply Array.ext (by rw [hA, hB])
  intro i h1 h2
  have e := h i (by omega)
  simpa [Array.getD_eq_getD_getElem?, h1, h2] using e

theorem extract_get {S : Array (Array Nat)} {k j : Nat} (hj : j < k) (hk : k ≤ S.size) :
    (S.extract 0 k)[j]! = S[j]! := by
  rw [getElem!_pos (S.extract 0 k) j (by simp; omega), getElem!_pos S j (by omega)]
  simp

theorem get!_mk_ofFn {m : ℕ} (f : Fin m → UInt8) {k : ℕ} (hk : k < m) :
    (ByteArray.mk (Array.ofFn f)).get! k = f ⟨k, hk⟩ := by
  simp only [ByteArray.get!]
  rw [getElem!_pos (Array.ofFn f) k (by simpa using hk), Array.getElem_ofFn]

theorem getD_eq_getElem! {R : Array ℕ} {i : ℕ} (h : i < R.size) : R[i]?.getD 0 = R[i]! := by
  rw [getElem!_pos R i h, Array.getElem?_eq_getElem h, Option.getD_some]

theorem getD_mem_toList {α : Type*} {a : Array α} {i : ℕ} (h : i < a.size) (d : α) :
    a.getD i d ∈ a.toList := by
  rw [Array.mem_toList_iff, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h,
    Option.getD_some]
  exact Array.getElem_mem h

theorem getD_push_lt {α : Type} {acc : Array α} {x : α} {t : ℕ} (d : α) (ht : t < acc.size) :
    (acc.push x).getD t d = acc.getD t d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt ht,
    Array.getElem?_eq_getElem ht]

theorem getD_push_of_lt {α : Type*} (G : Array α) (x d : α) {i : ℕ} (hi : i < G.size) :
    (G.push x).getD i d = G.getD i d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hi, Nat.ne_of_lt hi]

theorem getD_push_self {α : Type*} (G : Array α) (x d : α) : (G.push x).getD G.size d = x := by
  simp [Array.getD_eq_getD_getElem?]

theorem getElem!_eq_toList_getD {α : Type*} [Inhabited α] (A : Array α) (n : ℕ) :
    A[n]! = A.toList.getD n default := by
  rw [← Array.getElem!_toList, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]

theorem getElem!_map_arr {α β : Type*} [Inhabited α] [Inhabited β] (A : Array α) (f : α → β)
    {j : ℕ} (hj : j < A.size) : (A.map f)[j]! = f A[j]! := by
  rw [getElem!_pos _ j (by simpa using hj), Array.getElem_map, getElem!_pos A j hj]

theorem getElem!_map_nat (B : Array ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : i < B.size) :
    (B.map f)[i]! = f B[i]! := by
  rw [getElem!_pos (B.map f) i (by simpa using hi), getElem!_pos B i hi, Array.getElem_map]

theorem getElem!_mem' {α : Type} [Inhabited α] {a : Array α} {k : ℕ} (hk : k < a.size) :
    a[k]! ∈ a := by
  rw [getElem!_pos a k hk]
  exact Array.getElem_mem hk

theorem getElem!_mem_toList {α : Type*} [Inhabited α] (A : Array α) {k : ℕ} (hk : k < A.size) :
    A[k]! ∈ A.toList := by
  rw [getElem!_pos A k hk]
  exact Array.getElem_mem_toList hk

theorem getElem!_ofFn_lt {α : Type*} [Inhabited α] {n : ℕ} (f : Fin n → α) {i : ℕ} (hi : i < n) :
    (Array.ofFn f)[i]! = f ⟨i, hi⟩ := by
  rw [getElem!_pos (Array.ofFn f) i (by simpa using hi), Array.getElem_ofFn]

theorem getElem!_ofFn_nat {m : ℕ} (f : Fin m → ℕ) {i : ℕ} (hi : i < m) :
    (Array.ofFn f)[i]! = f ⟨i, hi⟩ := by
  rw [getElem!_pos (Array.ofFn f) i (by simpa using hi), Array.getElem_ofFn]

theorem getElem!_pair {α : Type*} [Inhabited α] (a b : α) :
    (#[a, b] : Array α)[0]! = a ∧ (#[a, b] : Array α)[1]! = b := ⟨rfl, rfl⟩

theorem getElem!_toArray_map {α β : Type*} [Inhabited β] (f : α → β) (js : List α) {l : ℕ}
    (hl : l < js.length) : (js.map f).toArray[l]! = f js[l] := by
  rw [getElem!_pos _ l (by simpa using hl)]
  simp

theorem getElem!_triple_one {α : Type*} [Inhabited α] (x y z : α) : #[x, y, z][1]! = y := rfl

theorem getElem!_triple_two {α : Type*} [Inhabited α] (x y z : α) : #[x, y, z][2]! = z := rfl

theorem getElem!_triple_zero {α : Type*} [Inhabited α] (x y z : α) : #[x, y, z][0]! = x := rfl

theorem getElem_toArray_ofFn {n : ℕ} (f : Fin n → Array ℕ) (i : Fin n) :
    ((List.ofFn f).toArray)[(i : ℕ)]! = f i := by
  simp

theorem get_set (a : Array ℕ) {i j : ℕ} (v : ℕ) (hj : j < a.size) :
    (a.set! i v)[j]! = if j = i then v else a[j]! := by
  rw [getElem!_pos _ j (by simp [hj]), getElem!_pos a j hj]
  simp only [Array.set!_eq_setIfInBounds]
  rw [Array.getElem_setIfInBounds hj]
  by_cases h : j = i
  · simp [h]
  · simp [h, Ne.symm h]

theorem k43_push_lt {α : Type} [Inhabited α] {a : Array α} {x : α} {i : ℕ} (h : i < a.size) :
    (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp; omega), Array.getElem_push_lt h, getElem!_pos a i h]

theorem letters_of_toList {W : Array (List ℕ)} {m : ℕ}
    (h : (W.toList.all fun w => w.all fun l => decide (l < m)) = true) :
    ∀ k < W.size, ∀ l ∈ W[k]!, l < m := by
  intro k hk l hl
  rw [List.all_eq_true] at h
  have h1 := h W[k]! (by rw [getElem!_pos W k hk]; exact Array.getElem_mem_toList hk)
  simpa using List.all_eq_true.1 h1 l hl

theorem map_toArray_get {α β : Type} [Inhabited β] (f : α → β) (L : List α) (d : α) {j : Nat}
    (hj : j < L.length) : (L.map f).toArray[j]! = f (L.getD j d) := by
  rw [getElem!_pos _ j (by simpa using hj), List.getD_eq_getElem _ _ hj]
  simp

theorem ofFn_getD {α : Type*} {m : ℕ} (f : Fin m → α) (x : α) {i : ℕ} (hi : i < m) :
    (Array.ofFn f).getD i x = f ⟨i, hi⟩ := by
  simp [Array.getD, hi]

theorem ofFn_getElem! {n : ℕ} {f : Fin n → ℕ} {i : ℕ} (hi : i < n) :
    (Array.ofFn (n := n) f)[i]! = f ⟨i, hi⟩ := by
  rw [getElem!_pos _ i (by simpa [Array.size_ofFn] using hi)]
  simp only [Array.getElem_ofFn]

theorem onSeven_getElem!_push_eq {A : Array (Array Nat)} {x : Array Nat} : (A.push x)[A.size]! = x := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq]

theorem push_get {α : Type} [Inhabited α] (a : Array α) (x : α) (e : Nat) :
    (a.push x)[e]! = if e < a.size then a[e]! else if e = a.size then x else default := by
  by_cases h1 : e < a.size
  · rw [ite_eq_left h1, getElem!_pos (a.push x) e (by simp; omega), getElem!_pos a e h1,
      Array.getElem_push_lt h1]
  · rw [ite_eq_right h1]
    by_cases h2 : e = a.size
    · subst h2
      rw [ite_eq_left rfl, getElem!_pos (a.push x) a.size (by simp), Array.getElem_push_eq]
    · rw [ite_eq_right h2, getElem!_neg (a.push x) e (by simp; omega)]

theorem replicate_false_get (n i : ℕ) : (Array.replicate n false)[i]! = false := by
  by_cases hcs : i < (Array.replicate n false).size
  · rw [getElem!_pos (Array.replicate n false) i hcs]; simp
  · rw [getElem!_neg (Array.replicate n false) i hcs]; rfl

theorem replicate_getElem!_false {k l : ℕ} : (Array.replicate k false)[l]! = false := by
  by_cases hl : l < (Array.replicate k false).size
  · rw [getElem!_pos _ l hl, Array.getElem_replicate]
  · rw [getElem!_neg _ l hl]
    rfl

theorem set_get' {α : Type} [Inhabited α] {a : Array α} {i j : Nat} {v : α} (hi : i < a.size) :
    (a.set! i v)[j]! = if j = i then v else a[j]! := by
  by_cases hj : j < a.size
  · have hj' : j < (a.set! i v).size := by simpa using hj
    rw [getElem!_pos _ j hj', getElem!_pos a j hj]
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds]
    by_cases hij : j = i
    · subst hij
      simp
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij]
  · have hj' : ¬ j < (a.set! i v).size := by simpa using hj
    have hij : j ≠ i := by omega
    rw [getElem!_neg _ j hj', getElem!_neg a j hj, ite_eq_right hij]

theorem toArray_getD {α : Type*} (l : List α) (i : ℕ) (d : α) : l.toArray.getD i d = l.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

section

variable {M : Type} [Inhabited M]

end

end CFSG
