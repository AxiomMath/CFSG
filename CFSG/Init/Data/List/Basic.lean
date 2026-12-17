module
public import Init.Core
public import Init.Data.Array.Basic
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Range
public import Init.Data.List.TakeDrop
public import Init.SimpLemmas


/-!
# Supplementary lemmas for `Init.Data.List.Basic`

Lemmas about notions from `Init.Data.List.Basic` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem all_congr_mem {l : List Nat} {p q : Nat → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.all p = l.all q :=
  Bool.eq_iff_iff.2 (by
    rw [List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun x hx => by rw [h x hx])

theorem all_eq_of {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.all p = l.all q := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall_congr' fun x => forall_congr' fun hx => by rw [h x hx]

theorem all_of_take_drop {α : Type} {f : α → Bool} (l : List α) (n : Nat)
    (h1 : (l.take n).all f = true) (h2 : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

theorem all_range {n : Nat} {p : Nat → Bool} (h : (List.range n).all p = true) :
    ∀ i < n, p i = true := fun i hi => List.all_eq_true.1 h i (List.mem_range.2 hi)

theorem all_range_of {n : Nat} {p : Nat → Bool} (h : ∀ i < n, p i = true) :
    (List.range n).all p = true :=
  List.all_eq_true.2 fun i hi => h i (List.mem_range.1 hi)

theorem all_take_drop {α : Type} {f : α → Bool} {L : List α} (c : Nat)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L]
  simp only [List.all_append, h1, h2, Bool.and_self]

theorem any_congr_mem4 {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.any f = l.any g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.any_cons, List.any_cons, h x List.mem_cons_self, any_congr_mem4 fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem any_mem {l : List Nat} {f g : Nat → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem any_range_congr {f g : Nat → Bool} : ∀ {n : Nat}, (∀ i < n, f i = g i) →
    (List.range n).any f = (List.range n).any g
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.any_append, List.any_append,
      any_range_congr fun i hi => h i (Nat.lt_succ_of_lt hi), List.any_cons, List.any_cons,
      h n (Nat.lt_succ_self n), List.any_nil, List.any_nil]

theorem countP_congr' {α : Type} : ∀ {l : List α} {f g : α → Bool}, (∀ a ∈ l, f a = g a) →
    l.countP f = l.countP g
  | [], _, _, _ => rfl
  | a :: l, f, g, H => by
    rw [List.countP_cons, List.countP_cons, H a List.mem_cons_self,
      countP_congr' fun b hb => H b (List.mem_cons_of_mem _ hb)]

theorem countP_range_congr {n : Nat} {f g : Nat → Bool} (h : ∀ i < n, f i = g i) :
    (List.range n).countP f = (List.range n).countP g :=
  List.countP_congr fun i hi => by rw [h i (List.mem_range.1 hi)]

theorem drop_drop_add {α : Type} (l : List α) (a n : Nat) : (l.drop a).drop n = l.drop (a + n) := by
  simp [List.drop_drop]

theorem eq_of_pairwise_lt : ∀ {l₁ l₂ : List Nat}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 (List.mem_cons_self ..)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 (List.mem_cons_self ..)) (by simp)
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 (List.mem_cons_self ..)) with e | e
      · exact e
      · rcases List.mem_cons.1 ((h b).2 (List.mem_cons_self ..)) with e' | e'
        · exact e'.symm
        · exact absurd (h₁.1 b e') (Nat.lt_asymm (h₂.1 a e))
    subst hab
    refine congrArg (a :: ·) (eq_of_pairwise_lt h₁.2 h₂.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
    · rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with e | e
      · exact absurd (h₁.1 x hx) (by omega)
      · exact e
    · rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with e | e
      · exact absurd (h₂.1 x hx) (by omega)
      · exact e

theorem filterMap_ite {α β : Type} (p : α → Bool) (g : α → β) : ∀ l : List α,
    l.filterMap (fun a => if p a then some (g a) else none) = (l.filter p).map g
  | [] => rfl
  | a :: l => by
    cases h : p a <;> simp [h, filterMap_ite p g l]

theorem filterMap_some_eq {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.filterMap f = l.map g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, h x (by simp), List.map_cons,
      filterMap_some_eq f g l fun y hy => h y (by simp [hy])]

theorem filter_len_add (p : Nat → Bool) (a b : Nat) :
    ((List.range (a + b)).filter p).length =
      ((List.range a).filter p).length + ((List.range b).filter fun d => p (a + d)).length := by
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  rfl

theorem filter_map' {α β : Type} (p : β → Bool) (f : α → β) : ∀ l : List α,
    (l.map f).filter p = (l.filter fun x => p (f x)).map f
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.filter_cons, List.filter_cons, filter_map' p f l]
    cases p (f x) <;> rfl

theorem filter_mapG {α β : Type} {L : List α} {f : α → β} {p : β → Bool} {q : α → Bool}
    (h : ∀ x ∈ L, p (f x) = q x) : (L.map f).filter p = (L.filter q).map f := by
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun x hx => h x hx

theorem find?_congr' {l : List Nat} {p q : Nat → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.find?_cons, List.find?_cons, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem find_go (f : Nat → Bool) (d : Nat) : ∀ (m j : Nat),
    Nat.rec (motive := fun _ => Nat → Nat) (fun _ => d)
      (fun _ ih j => Bool.rec (motive := fun _ => Nat) (ih (Nat.succ j)) j (f j)) m j =
    ((List.range' j m).find? f).getD d
  | 0, _ => rfl
  | m + 1, j => by
    change Bool.rec (motive := fun _ => Nat) (Nat.rec (motive := fun _ => Nat → Nat) (fun _ => d)
      (fun _ ih j => Bool.rec (motive := fun _ => Nat) (ih (Nat.succ j)) j (f j)) m (j + 1)) j
        (f j) = _
    rw [List.range'_succ, List.find?_cons]
    cases f j
    · exact find_go f d m (j + 1)
    · rfl

theorem find_range {P : Nat → Bool} {L : Nat} (hP : P L = true) (hl : ∀ i < L, P i = false) :
    ∀ n, L < n → (List.range n).find? P = some L
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_or_ge L n with h' | h'
    · rw [find_range hP hl n h']
      rfl
    · have e : L = n := by omega
      subst e
      have h0 : (List.range L).find? P = none :=
        List.find?_eq_none.2 fun x hx => by simp [hl x (List.mem_range.1 hx)]
      rw [h0]
      simp [hP]

theorem flatMap_congr' {α β : Type} {f g : α → List β} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  unfold List.flatMap
  rw [List.map_congr_left h]

theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem foldl_eq_of_mem {α β : Type} {f f' : β → α → β} :
    ∀ (l : List α) (b : β), (∀ x ∈ l, ∀ y, f y x = f' y x) → l.foldl f b = l.foldl f' b
  | [], _, _ => rfl
  | x :: l, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h x (by simp)]
    exact foldl_eq_of_mem l _ fun x' hx' => h x' (by simp [hx'])

theorem foldl_fixedT {β : Type} (g : β → Nat → β) (b : β) :
    ∀ l : List Nat, (∀ h ∈ l, g b h = b) → l.foldl g b = b
  | [], _ => rfl
  | h :: l, H => by
    rw [List.foldl_cons, H h (List.mem_cons_self ..)]
    exact foldl_fixedT g b l fun h' hh' => H h' (List.mem_cons_of_mem _ hh')

theorem foldr_range_addP (f : Nat → Nat → Nat) (t a b : Nat) :
    (List.range (a + b)).foldr f t = (List.range a).foldr f ((List.range b).foldr
      (fun l s => f (a + l) s) t) := by
  rw [List.range_add, List.foldr_append, List.foldr_map]

theorem getD_range_map (f : Nat → Nat) {N k : Nat} (hk : k < N) :
    ((List.range N).map f).toArray.getD k 0 = f k := by
  simp [Array.getD_eq_getD_getElem?, hk]

theorem length_le_of_nodupT {n : Nat} {l : List Nat} (hl : l.Nodup) (h : ∀ p ∈ l, p < n) :
    l.length ≤ n := by
  have := hl.length_le_of_subset (l₂ := List.range n) fun p hp => List.mem_range.2 (h p hp)
  simpa using this

theorem map_range11 {α : Type} (f : Nat → α) :
    (List.range 11).map f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10] := rfl

theorem mem_tf (b : Bool) : b ∈ [true, false] := by cases b <;> simp

theorem mkAll_congr {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.all_cons, List.all_cons, h x List.mem_cons_self, mkAll_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem mkRange_congr {f g : Nat → Bool} : ∀ {n : Nat}, (∀ i < n, f i = g i) →
    (List.range n).all f = (List.range n).all g
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.all_append, List.all_append,
      mkRange_congr fun i hi => h i (Nat.lt_succ_of_lt hi), List.all_cons, List.all_cons,
      h n (Nat.lt_succ_self n), List.all_nil, List.all_nil]

theorem ofList_ne_empty (l : List Char) : decide (String.ofList l ≠ "") = !l.isEmpty := by
  cases l with
  | nil => simp
  | cons x xs =>
    have : String.ofList (x :: xs) ≠ "" := by
      intro h
      have := congrArg String.toList h
      simp at this
    simp

theorem range4 : List.range 4 = [0, 1, 2, 3] := rfl

theorem range8 : List.range 8 = List.range' 0 8 := List.range_eq_range'

theorem rangeArr_push (p : Nat → Nat) (m : Nat) :
    (((List.range m).map p).toArray).push (p m) = ((List.range (m + 1)).map p).toArray := by
  rw [List.range_succ, List.map_append]
  simp

theorem range_all_iff (n : Nat) (f : Nat → Bool) :
    (List.range n).all f = true ↔ ∀ p < n, f p = true := by
  simp [List.all_eq_true, List.mem_range]

theorem recL_all (P : Nat → Bool) : ∀ l : List Nat,
    List.rec (motive := fun _ => Bool) true (fun y _ ih => Bool.and (P y) ih) l = true →
      ∀ y ∈ l, P y = true
  | [], _, y, hy => absurd hy List.not_mem_nil
  | x :: l, h, y, hy => by
    have h' : Bool.and (P x)
        (List.rec (motive := fun _ => Bool) true (fun y _ ih => Bool.and (P y) ih) l) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.1 hy with hy | hy
    · rw [hy]
      exact h'.1
    · exact recL_all P l h'.2 y hy

theorem tmList_all_and {α : Type} (l : List α) (p q : α → Bool) :
    (l.all fun a => p a && q a) = (l.all p && l.all q) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.all_cons, List.all_cons, List.all_cons, ih]; ac_rfl

theorem tr_all_range {n : Nat} {f : Nat → Bool} : (List.range n).all f = true ↔ ∀ i < n, f i = true := by
  simp [List.all_eq_true, List.mem_range]

theorem zfFilter_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) →
    l.filter p = l.filter q
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filter_cons, List.filter_cons, h x List.mem_cons_self,
      zfFilter_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem zip_map_same {α β γ : Type} (f : α → β) (g : α → γ) :
    ∀ xs : List α, (xs.map f).zip (xs.map g) = xs.map fun x => (f x, g x)
  | [] => rfl
  | x :: xs => by simp [zip_map_same f g xs]

section

theorem all_congr_memF {α : Type _} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem any_mono {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ k ∈ l, p k = true → q k = true) (hp : l.any p = true) : l.any q = true := by
  obtain ⟨k, hk, hpk⟩ := List.any_eq_true.1 hp
  exact List.any_eq_true.2 ⟨k, hk, h k hk hpk⟩

theorem foldl_range_eq_rec {α : Type} (F : α → Nat → α) (a : α) : ∀ n,
    (List.range n).foldl F a = Nat.rec (motive := fun _ => α) a (fun k acc => F acc k) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_range_eq_rec F a n]
    rfl

theorem foldr_range_succ' (f : Nat → Nat → Nat) (M s : Nat) :
    (List.range (M + 1)).foldr f s = (List.range M).foldr f (f M s) := by
  rw [List.range_succ, List.foldr_append]
  rfl

theorem range6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl

theorem rangeArr_size (p : Nat → Nat) (m : Nat) : ((List.range m).map p).toArray.size = m := by
  simp

end

end CFSG
