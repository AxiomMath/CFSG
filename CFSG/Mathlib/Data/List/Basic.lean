module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.LawfulXor.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring.RingNF
public import Std.Data.HashMap.Lemmas
public import Init.Control.Basic
public import Init.Control.Id
public import Init.Control.Lawful.Basic
public import Init.Core
public import Init.Data.Bool
public import Init.Data.Cast
public import Init.Data.Char.Basic
public import Init.Data.Char.Lemmas
public import Init.Data.Char.Order
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.BasicAux
public import Init.Data.List.Control
public import Init.Data.List.FinRange
public import Init.Data.List.Find
public import Init.Data.List.Lemmas
public import Init.Data.List.Monadic
public import Init.Data.List.Nat.Find
public import Init.Data.List.Nat.Pairwise
public import Init.Data.List.Nat.Range
public import Init.Data.List.Nat.TakeDrop
public import Init.Data.List.OfFn
public import Init.Data.List.Pairwise
public import Init.Data.List.Perm
public import Init.Data.List.Range
public import Init.Data.List.Sort.Basic
public import Init.Data.List.Sort.Lemmas
public import Init.Data.List.TakeDrop
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lcm
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Package
public import Init.Data.NeZero
public import Init.Data.Option.Basic
public import Init.Data.Ord.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Order.LemmasExtra
public import Init.Data.Zero
public import Init.GetElem
public import Init.GrindInstances.Ring.Nat
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Group.Nat.Units
public import Mathlib.Data.Char

/-!
# Supplementary lemmas for `Mathlib.Data.List.Basic`

Lemmas about notions from `Mathlib.Data.List.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem all_congr_list {M : Type*} {C D : List M} (h : ∀ x, x ∈ C ↔ x ∈ D) (p : M → Bool) :
    C.all p = D.all p := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  simp only [h]

theorem all_eq_true_of_take_drop {α : Type*} {p : α → Bool} {l : List α} (k : Nat)
    (h₁ : (l.take k).all p = true) (h₂ : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, h₁, h₂]
  rfl

theorem all_lt_of {w : List ℕ} {n : ℕ} (h : w.all (· < n) = true) : ∀ i ∈ w, i < n :=
  fun i hi => of_decide_eq_true (List.all_eq_true.1 h i hi)

theorem all_of_groups {α : Type} {p : α → Bool} {fs : List α} {k m : Nat}
    (hm : fs.length ≤ m * k) (h : ∀ i < m, ((fs.drop (i * k)).take k).all p = true) :
    fs.all p = true := by
  have key : ∀ j ≤ m, (fs.take (j * k)).all p = true := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Nat.succ_mul, List.take_add, List.all_append, ih (by omega), h j (by omega)]
      rfl
  rw [← List.take_of_length_le hm]
  exact key m le_rfl

theorem all_of_slices {α : Type} (f : α → Bool) (c : ℕ) :
    ∀ (K : ℕ) (L : List α), L.length ≤ c * K →
      (∀ k < K, ((L.drop (c * k)).take c).all f = true) → L.all f = true
  | 0, L, hL, _ => by
    rw [List.length_eq_zero_iff.1 (show L.length = 0 by omega)]
    rfl
  | K + 1, L, hL, h => by
    rw [← List.take_append_drop c L, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), all_of_slices f c K _ (by simp; rw [Nat.mul_succ] at hL; omega)
      fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rwa [List.drop_drop, show c + c * k = c * (k + 1) by ring]

theorem all_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) (p : α → Bool) :
    l₁.all p = l₂.all p := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall_congr' fun x => imp_congr_left h.mem_iff

theorem all_zip_of {α β : Type} {l : List α} {m : List β} {f : α × β → Bool}
    (h : ∀ i (hl : i < l.length) (hm : i < m.length), f (l[i], m[i]) = true) :
    (l.zip m).all f = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hi' : i < min l.length m.length := by simpa using hi
  rw [List.getElem_zip]
  exact h i (by omega) (by omega)

theorem any_congr_list {M : Type*} {C D : List M} (h : ∀ x, x ∈ C ↔ x ∈ D) (p : M → Bool) :
    C.any p = D.any p := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  simp only [h]

theorem any_range_of{m : ℕ} {f : ℕ → Bool} (i : ℕ) (hi : i < m) (h : f i = true) :
    (List.range m).any f = true :=
  List.any_eq_true.2 ⟨i, List.mem_range.2 hi, h⟩

theorem app_lt {u v : List ℕ} (hu : ∀ l ∈ u, l < 26) (hv : ∀ l ∈ v, l < 26) : ∀ l ∈ u ++ v, l < 26 :=
  fun l hl => (List.mem_append.1 hl).elim (hu l) (hv l)

theorem burnsideF48s_e_getD_map {α β : Type*} (f : α → β) (l : List α) {i : ℕ}
    (hi : i < l.length) (d : β) (d' : α) : (l.map f).getD i d = f (l.getD i d') := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
  simp

theorem burnsideF48s_getD_map_range {α : Type*} (f : ℕ → α) {n i : ℕ} (hi : i < n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem burnsideF48s_u42e_getD0 {Ws : List (List (Fin 5 × Bool))} (hn : 0 < Ws.length)
    (h : Ws.getD 0 [(0, true)] = []) : Ws.getD 0 [] = [] := by
  rw [List.getD_eq_getElem _ _ hn] at h ⊢
  exact h

theorem ch_getD_T (T : ℕ → Prop) (h0 : T 0) (items : List ℕ) (hi : ∀ a ∈ items, T a) (k : ℕ) :
    T (items.getD k 0) := by
  by_cases hk : k < items.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact hi _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (show items.length ≤ k by omega)]
    exact h0

theorem ch_getD_gen (gens : List (ℕ → ℕ)) (T : ℕ → Prop) (h0 : T 0)
    (hg : ∀ f ∈ gens, ∀ a, T a → T (f a)) (k a : ℕ) (ha : T a) :
    T ((gens.getD k (fun _ => 0)) a) := by
  by_cases hk : k < gens.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact hg _ (List.getElem_mem hk) a ha
  · rw [List.getD_eq_default _ _ (show gens.length ≤ k by omega)]
    exact h0

theorem dvd_foldl_gcd (d : ℕ) (l : List ℤ) (hl : ∀ x ∈ l, (d : ℤ) ∣ x) :
    ∀ g : ℕ, d ∣ g → d ∣ l.foldl (fun g x => Nat.gcd g x.natAbs) g := by
  induction l with
  | nil => intro g hg; exact hg
  | cons a t ih =>
    intro g hg
    refine ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _ ?_
    exact Nat.dvd_gcd hg (Int.natCast_dvd.1 (hl a List.mem_cons_self))

theorem eq_of_mem_of_length_le_one {α : Type*} {l : List α} (h : l.length ≤ 1) {y y' : α}
    (hy : y ∈ l) (hy' : y' ∈ l) : y = y' := by
  match l, h with
  | [], _ => simp at hy
  | [z], _ =>
    rw [List.mem_singleton] at hy hy'
    rw [hy, hy']
  | _ :: _ :: _, h => simp at h

theorem eraseDups_nodup (l : List ℕ) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.eraseDups_cons, List.nodup_cons, List.mem_eraseDups]
      refine ⟨by simp, ih _ ?_ _ rfl⟩
      rw [← h, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem exists_first {α : Type*} (p : α → Prop) :
    ∀ l : List α, (∃ a ∈ l, p a) →
      ∃ pre a post, l = pre ++ a :: post ∧ p a ∧ ∀ b ∈ pre, ¬ p b
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : p a
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · obtain ⟨b, hb, hpb⟩ := h
      have hb' : b ∈ l := by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact absurd hpb ha
        · exact hb
      obtain ⟨pre, c, post, rfl, hc, hpre⟩ := exists_first p l ⟨b, hb', hpb⟩
      refine ⟨a :: pre, c, post, rfl, hc, fun d hd => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ha
      · exact hpre d hd

theorem exists_index_of_mem {ws : List (List ℤ)} (hl : ws.length = 2) {w : List ℤ}
    (hw : w ∈ ws) : ∃ j < 2, ws.getD j [] = w := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  exact ⟨j, hl ▸ hj, List.getD_eq_getElem _ _ hj⟩

theorem exists_zip {α β : Type*} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length → ∀ x ∈ l₁, ∃ y, (x, y) ∈ l₁.zip l₂
  | [], _, _, x, hx => by simp at hx
  | _ :: _, [], hl, _, _ => by simp at hl
  | a :: l₁, b :: l₂, hl, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, by simp⟩
    · obtain ⟨y, hy⟩ := exists_zip l₁ l₂ (by simpa using hl) x hx
      exact ⟨y, by simp [hy]⟩

theorem f12_getD_mem {α : Type} (l : List α) (d : α) {j : ℕ} (h : j < l.length) :
    l.getD j d ∈ l := by
  rw [List.getD_eq_getElem (l := l) (d := d) h]
  exact List.getElem_mem h

theorem fold_range'_ind {β : Type} (f : β → Nat → β) (P : Nat → β → Prop) (m : Nat) (b : β)
    (h0 : P 0 b) (h : ∀ j < m, ∀ b, P j b → P (j + 1) (f b j)) :
    P m ((List.range' 0 m).foldl f b) := by
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [List.range'_concat, List.foldl_append]
    simpa using h m (by omega) _ (ih fun j hj b hb => h j (by omega) b hb)

theorem foldl_congr_mem {f g : ℕ → ℕ → ℕ} :
    ∀ (l : List ℕ) (a : ℕ), (∀ b ∈ l, ∀ x, f x b = g x b) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
    rw [List.foldl_cons, List.foldl_cons, h b (by simp) a]
    exact foldl_congr_mem l _ fun b' hb' x => h b' (by simp [hb']) x

theorem foldl_congr_range {f g : Nat → Nat → Nat} {m : Nat} (h : ∀ s, ∀ i < m, f s i = g s i)
    (s : Nat) : (List.range m).foldl f s = (List.range m).foldl g s :=
  List.foldl_ext f g s fun a b hb => h a b (List.mem_range.1 hb)

theorem foldl_count (l : List ℕ) (p : ℕ → Bool) (c : ℕ) :
    l.foldl (fun c i => if p i then c + 1 else c) c = c + (l.filter p).length := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases h : p x = true
    · simp only [h, ite_true, ih, List.length_cons]
      omega
    · simp only [h, ih]
      simp

theorem foldl_or_testBit : ∀ (L : List Nat) (acc q : Nat),
    (L.foldl (fun m x => m ||| (1 <<< x)) acc).testBit q = (acc.testBit q || L.contains q)
  | [], acc, q => by simp
  | x :: L, acc, q => by
    rw [List.foldl_cons, foldl_or_testBit L, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      List.contains_cons]
    by_cases h : x = q
    · subst h
      simp
    · have h' : (q == x) = false := beq_eq_false_iff_ne.2 (Ne.symm h)
      simp [h, h']

theorem foldl_xor_acc (p : ℕ → Bool) (g : ℕ → ℕ) : ∀ (l : List ℕ) (a : ℕ),
    l.foldl (fun acc j => if p j then acc ^^^ g j else acc) a =
      a ^^^ l.foldl (fun acc j => if p j then acc ^^^ g j else acc) 0
  | [], a => by simp
  | j :: l, a => by
    simp only [List.foldl_cons]
    rw [foldl_xor_acc p g l, foldl_xor_acc p g l (if p j then 0 ^^^ g j else 0)]
    split_ifs <;> simp [Nat.xor_assoc]

theorem foldr_ite_xor (L : List ℕ) (f : ℕ → ℕ) (b : ℕ → Bool) :
    L.foldr (fun c acc => if b c then f c ^^^ acc else acc) 0 =
      L.foldr (fun c acc => (if b c then f c else 0) ^^^ acc) 0 := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    simp only [List.foldr_cons, ih]
    cases b c <;> simp

theorem foldr_xor_init (f : ℕ → ℕ) : ∀ (l : List ℕ) (s : ℕ),
    l.foldr (fun k a => f k ^^^ a) s = l.foldr (fun k a => f k ^^^ a) 0 ^^^ s
  | [], s => by simp
  | a :: l, s => by
    rw [List.foldr_cons, List.foldr_cons, foldr_xor_init f l s, Nat.xor_assoc]

theorem foldr_xor_lt (L : List ℕ) (f : ℕ → ℕ) (hf : ∀ c, f c < 256) :
    L.foldr (fun c acc => f c ^^^ acc) 0 < 256 := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.foldr_cons]
    exact Nat.xor_lt_two_pow (n := 8) (hf c) ih

theorem foldr_xor_split (L : List ℕ) (f g : ℕ → ℕ) :
    L.foldr (fun c acc => (f c ^^^ g c) ^^^ acc) 0 =
      L.foldr (fun c acc => f c ^^^ acc) 0 ^^^ L.foldr (fun c acc => g c ^^^ acc) 0 := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.foldr_cons, ih]
    ac_rfl

theorem foldr_xor_zero {g : ℕ → ℕ} :
    ∀ {L : List ℕ}, (∀ c ∈ L, g c = 0) → L.foldr (fun c acc => g c ^^^ acc) 0 = 0
  | [], _ => rfl
  | a :: L, h => by
    rw [List.foldr_cons, h a List.mem_cons_self,
      foldr_xor_zero fun c hc => h c (List.mem_cons_of_mem _ hc), Nat.zero_xor]

theorem g2d_getD_map_range {α : Type} (f : ℕ → α) {n i : ℕ} (hi : i < n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  simp [hi]

theorem getD0_of_lt {L : List ℕ} {k : ℕ} (hk : k < L.length) : L.getD k 0 = L[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem getD3_lt {a b c : Nat} (ha : a < 128) (hb : b < 128) (hc : c < 128) (k : Nat) :
    [a, b, c].getD k 0 < 128 := by
  rcases k with _ | _ | _ | k <;> simp [ha, hb, hc]

theorem getD_default' {α : Type} (l : List α) (n : ℕ) (d : α) (h : l.length ≤ n) :
    l.getD n d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_ge {q : List Nat} {j : Nat} (h : q.length ≤ j) : q.getD j 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_irrel {l : List ℕ} {i : ℕ} (h : i < l.length) (a b : ℕ) : l.getD i a = l.getD i b := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem getD_lt64 {A : List ℕ} (hA : ∀ x ∈ A, x < 64) (i : ℕ) : A.getD i 0 < 64 := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : A[i]? with _ | a
  · simp
  · exact hA a (List.mem_of_getElem? h)

theorem getD_lt_256 {l : List Nat} (hl : ∀ x ∈ l, x < 256) (i : Nat) : l.getD i 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp
  | some x => simpa using hl x (List.mem_of_getElem? h)

theorem getD_mapL {α β : Type} (f : α → β) (ds : List (List α)) (r : Nat) :
    (ds.map (List.map f)).getD r [] = (ds.getD r []).map f := by
  rw [← List.map_nil (f := f), List.getD_map]

theorem getD_mapT {α β : Type} (f : α → β) (l : List α) (d : α) (d' : β) {i : Nat}
    (hi : i < l.length) : (l.map f).getD i d' = f (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

theorem getD_map_mul (v : List ℤ) (s : ℤ) (j : ℕ) : (v.map (s * ·)).getD j 0 = s * v.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v[j]? <;> simp

theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_map_range16 (f : ℕ → ℕ) {z : ℕ} (hz : z < 16) :
    ((List.range 16).map f).getD z 0 = f z := by
  simp [List.getD_eq_getElem?_getD, hz]

theorem getD_map_zero (f : ℕ → ℕ) (hf : f 0 = 0) (l : List ℕ) (i : ℕ) : (l.map f).getD i 0 = f (l.getD i 0) := by
  have := List.getD_map (f := f) (l := l) (n := i) (d := 0)
  rwa [hf] at this

theorem getD_mem' {α : Type*} {l : List α} {i : ℕ} (d : α) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem getD_mem_list {α : Type*} {L : List α} {k : ℕ} (hk : k < L.length) (d : α) : L.getD k d ∈ L := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem getD_mem_of_lt {α : Type*} {l : List α} {i : ℕ} {d : α} (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem _

theorem getD_mem_or {α : Type*} (l : List α) (m : Nat) (d : α) : l.getD m d ∈ l ∨ l.getD m d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[m]? with
  | none => exact Or.inr rfl
  | some a => exact Or.inl (List.mem_of_getElem? h)

theorem getD_ofFn_eq {n : ℕ} (γ : Fin n → ℤ) (j : Fin n) : (List.ofFn γ).getD j.val 0 = γ j := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_range {n w : ℕ} (hw : w < n) : (List.range n).getD w 0 = w := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_range]; exact hw), List.getElem_range]

theorem getD_zipWith_sub {v w : List ℤ} {n j : ℕ} (hv : v.length = n) (hw : w.length = n)
    (hj : j < n) : (List.zipWith (· - ·) v w).getD j 0 = v.getD j 0 - w.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, hv, hw, hj]

theorem headD_drop : ∀ (l : List ℕ) (j : ℕ), (l.drop j).headD 0 = l.getD j 0
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: l, j + 1 => by
    rw [List.drop_succ_cons, headD_drop l j]
    simp

theorem ivFind_congr {p q : ℕ → Bool} : ∀ {l : List ℕ}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
      ivFind_congr fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem kn_foldl_insert_of_ne (f : ℕ → ℕ) (k : ℕ) :
    ∀ (l : List ℕ) (m : Std.HashMap ℕ ℕ), (∀ q ∈ l, f q ≠ k) →
      (l.foldl (fun m p => m.insert (f p) p) m)[k]? = m[k]?
  | [], _, _ => rfl
  | a :: l, m, h => by
    rw [List.foldl_cons, kn_foldl_insert_of_ne f k l _ fun q hq => h q (List.mem_cons_of_mem _ hq),
      Std.HashMap.getElem?_insert]
    simp [h a List.mem_cons_self]

theorem letters_getD {OWl : List (List ℕ)} (hl : ∀ w ∈ OWl, ∀ s ∈ w, s < 6) (x : ℕ) :
    ∀ s ∈ OWl.getD x [], s < 6 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : OWl[x]? with
  | none => simp
  | some w => simpa using hl w (List.mem_of_getElem? h)

theorem levTwoS3b_zipWith_ofFn (n : ℕ) (F : ℤ → ℤ → ℤ) (f g : Fin n → ℤ) :
    List.zipWith F (List.ofFn f) (List.ofFn g) = List.ofFn (fun i => F (f i) (g i)) := by
  apply List.ext_getElem
  · simp [List.length_zipWith]
  · intro i h1 h2
    rw [List.getElem_zipWith, List.getElem_ofFn, List.getElem_ofFn, List.getElem_ofFn]

theorem list_eq_seven {l : List ℕ} (h : l.length = 7) :
    ∃ x0 x1 x2 x3 x4 x5 x6 : ℕ, l = [x0, x1, x2, x3, x4, x5, x6] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all

theorem list_getElem!_mem {l : List ℕ} {k : ℕ} (hk : k < l.length) : l[k]! ∈ l := by
  rw [getElem!_pos l k hk]
  exact List.getElem_mem hk

theorem map_getD_eq {A : List ℕ} {n : ℕ} (h : A.length = n) : (List.range n).map (A.getD · 0) = A := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, h2]

theorem map_getD_range (E : List ℕ) : (List.range E.length).map (fun p => E.getD p 0) = E := by
  apply List.ext_getElem (by simp)
  intro i _ h2
  simp [List.getElem?_eq_getElem h2]

theorem map_range_getElem! (l : List ℕ) : (List.range l.length).map (fun r => l[r]!) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [h2]

theorem map_val_finRange (m : ℕ) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem <;> simp

theorem mem_of_getD {l : List (List ℕ)} {n k : ℕ} (h : k ∈ l.getD n []) :
    ∃ x ∈ l, k ∈ x := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hx : l[n]? with
  | none => simp [hx] at h
  | some x =>
    rw [hx] at h
    exact ⟨x, List.mem_of_getElem? hx, h⟩

theorem mem_of_lookup {pairs : List (ℕ × ℕ)} {r r' : ℕ} (h : pairs.lookup r = some r') :
    (r, r') ∈ pairs := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp

theorem mem_reps {l : List ℕ} {i : ℕ} (h : i ∈ l) : ∃ j < l.length, l.getD j 0 = i := by
  obtain ⟨j, hj, hji⟩ := List.getElem_of_mem h
  exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, hji]⟩

theorem mem_zero_one {i : ℕ} (hi : i < 2) : i ∈ [0, 1] := by
  interval_cases i <;> simp

theorem mem_zip_of {α β : Type} {l₁ : List α} {l₂ : List β} (hlen : l₁.length = l₂.length)
    {a : α} (ha : a ∈ l₁) : ∃ b, (a, b) ∈ l₁.zip l₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hi' : i < l₂.length := by rw [← hlen]; exact hi
  exact ⟨l₂[i], List.mem_iff_getElem.2 ⟨i, by simp [List.length_zip, hi, hi'], by simp⟩⟩

theorem mergeSort_eq_of_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    (l₁.mergeSort fun a b => decide (a ≤ b)) = l₂.mergeSort fun a b => decide (a ≤ b) := by
  have hs : ∀ l : List ℕ, (l.mergeSort fun a b => decide (a ≤ b)).Pairwise (· ≤ ·) := fun l =>
    (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l).imp
      fun h => by simpa using h
  exact List.Perm.eq_of_pairwise' (hs l₁) (hs l₂)
    ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm))

theorem msg_lt_app {u v : List ℕ} (hu : ∀ g ∈ u, g < 12) (hv : ∀ g ∈ v, g < 12) :
    ∀ g ∈ u ++ v, g < 12 := fun g hg => (List.mem_append.1 hg).elim (hu g) (hv g)

theorem nil_lt : ∀ l ∈ ([] : List ℕ), l < 26 := fun _ h => absurd h List.not_mem_nil

theorem nodup_five {G : Type*} {a b c d e : G} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : [a, b, c, d, e].Nodup := by
  simp [List.nodup_cons, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]

theorem nodup_of_inj {L : List Nat} {f : Nat → Nat} {n : Nat} (hl : L.length = n)
    (hf : ∀ i < n, f i = L[i]?.getD 0) (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j) : L.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ e
  have hi' : i < n := by omega
  have hj' : j < n := by omega
  have ei := hf i hi'
  have ej := hf j hj'
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at ei
  rw [List.getElem?_eq_getElem hj, Option.getD_some] at ej
  simp only [List.get_eq_getElem] at e
  exact Fin.ext (hinj i hi' j hj' (by rw [ei, ej, e]))

theorem not_contains {k : ℕ} {l : List ℕ} (h : k ∉ l) : l.contains k = false := by
  cases hh : l.contains k
  · rfl
  · exact absurd (List.mem_of_elem_eq_true hh) h

theorem ofFn_eq_map_range (n : ℕ) (f : ℕ → ℕ) :
    List.ofFn (n := n) (fun i => f i) = (List.range n).map f :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp

theorem ofFn_getD_int {n : ℕ} (f : Fin n → ℤ) (k : ℕ) (hk : k < n) :
    (List.ofFn f).getD k 0 = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem pk4_getD_append_left (l₁ l₂ : List ℕ) (i : ℕ) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_append]; omega), List.getElem?_eq_getElem h]
  congr 1
  rw [List.getElem_append_left h]

theorem pk4_getD_append_right (l₁ l₂ : List ℕ) (i : ℕ) (h : l₁.length ≤ i)
    (hi : i < (l₁ ++ l₂).length) : (l₁ ++ l₂).getD i 0 = l₂.getD (i - l₁.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (by rw [List.length_append] at hi; omega)]
  congr 1
  rw [List.getElem_append_right h]

theorem rfAll_take_drop {α : Type} (l : List α) (k : ℕ) (f : α → Bool) :
    l.all f = ((l.take k).all f && (l.drop k).all f) := by
  rw [← List.all_append, List.take_append_drop]

theorem rf_map_range_eq_ofFn {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

theorem slc_getD_map {f : ℕ → ℕ} {l : List ℕ} {i : ℕ} (hi : i < l.length) (a b : ℕ) :
    (l.map f).getD i a = f (l.getD i b) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]

theorem take_getD (l : List ℕ) {d i : ℕ} (hi : i < d) : (l.take d).getD i 0 = l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]

theorem testBit_foldl_mask (l : List ℕ) (m c : ℕ) :
    (l.foldl (fun m c => m ||| 1 <<< c) m).testBit c = true ↔ m.testBit c = true ∨ c ∈ l := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_lor, Nat.one_shiftLeft, Nat.testBit_two_pow,
      List.mem_cons]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    tauto

theorem zipWith_ofFn_e8 {n : ℕ} (f : ℤ → ℤ → ℤ) (a b : Fin n → ℤ) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn fun i => f (a i) (b i) :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by simp

theorem zip_map_self {α β : Type*} (f : α → β) :
    ∀ l : List α, l.zip (l.map f) = l.map fun a => (a, f a)
  | [] => rfl
  | a :: l => by simp [zip_map_self f l]

section

variable {n : ℕ}

theorem twlk_getD_lt {l : List ℕ} (hl : ∀ g ∈ l, g < n) (hn : 0 < n) (i : ℕ) : l.getD i 0 < n := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simpa using hn
  | some x => simpa using hl x (List.mem_of_getElem? h)

end

section

theorem all_mem_of_take_drop {α : Type} {P : α → Prop} {l : List α} (n : ℕ)
    (h1 : ∀ a ∈ l.take n, P a) (h2 : ∀ a ∈ l.drop n, P a) : ∀ a ∈ l, P a := by
  intro a ha
  rw [← List.take_append_drop n l, List.mem_append] at ha
  exact ha.elim (h1 a) (h2 a)

theorem all_of_keyChunks {α : Type*} (l : List α) (p : α → Bool) (c m : Nat)
    (hlen : l.length ≤ m * c) (h : ∀ j < m, ((l.drop (j * c)).take c).all p = true) :
    l.all p = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0
      rw [Nat.mul_zero] at hlen
      omega
    · exact h0
  have hj : i / c < m := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  have h1 := List.all_eq_true.1 (h (i / c) hj)
  apply h1
  have hmod : i % c < c := Nat.mod_lt _ hc
  have hi' : i / c * c + i % c = i := Nat.div_add_mod' i c
  have hlt : i % c < ((l.drop (i / c * c)).take c).length := by
    simp only [List.length_take, List.length_drop]
    omega
  rw [List.mem_iff_getElem]
  refine ⟨i % c, hlt, ?_⟩
  simp only [List.getElem_take, List.getElem_drop, hi']

theorem bs_getD_append_single (l : List Nat) (q k : Nat) :
    (l ++ [q]).getD k 0 = if k = l.length then q else l.getD k 0 := by
  by_cases h1 : k < l.length
  · rw [ite_eq_right (by omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left h1]
  · by_cases h2 : k = l.length
    · subst h2
      simp [List.getD_eq_getElem?_getD]
    · rw [ite_eq_right h2]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by omega)]

theorem cg_getD_lt {m : List ℕ} {B : ℕ} (hB : 0 < B) (h : ∀ x ∈ m, x < B) (k : ℕ) :
    m.getD k 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : m[k]? with
  | none => exact hB
  | some x => exact h x (List.mem_of_getElem? hk)

theorem cm72_forall_mem {α : Type} {f : α → Bool} {d : α} {l : List α}
    (h : ∀ i < l.length, f (l.getD i d) = true) : ∀ x ∈ l, f x = true := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have := h i hi
  rwa [List.getD_eq_getElem _ _ hi] at this

lemma cs6_getD_append_singleton {α : Type*} (l : List α) (a d : α) {n : ℕ}
    (h : n = l.length) : (l ++ [a]).getD n d = a := by
  subst h
  rw [List.getD_append_right (l := l) (l' := [a]) (d := d) (n := l.length) (le_refl _),
    Nat.sub_self]
  rfl

theorem eq_singleton_of_nodup {α : Type*} {l : List α} {q : α} (hl : l.Nodup)
    (h : ∀ p, p ∈ l ↔ p = q) : l = [q] :=
  List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hl (List.nodup_singleton q)).2
    fun p => by rw [h, List.mem_singleton])

theorem find?_range {p : ℕ → Bool} {n m : ℕ} (hm : m < n) (hp : p m = true)
    (h : ∀ k < m, p k = false) : (List.range n).find? p = some m := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hp, m, by simpa using hm, by simp, fun j hj => ?_⟩
  simp only [List.getElem_range, Bool.not_eq_true']
  exact h j hj

theorem find_getD_lt {n : ℕ} (hn : 0 < n) (f : ℕ → Bool) :
    ((List.range n).find? f).getD 0 < n := by
  cases h : (List.range n).find? f with
  | none => simpa using hn
  | some m => simpa using List.mem_of_find?_eq_some h

theorem flatten_index {B : Nat} : ∀ {chs : List (List Nat)},
    (∀ i, i + 1 < chs.length → (chs.getD i []).length = B) →
    ∀ t < chs.flatten.length, ∃ i < chs.length, ∃ j < (chs.getD i []).length,
      t = B * i + j ∧ chs.flatten.getD t 0 = (chs.getD i []).getD j 0
  | [], _, t, ht => by simp at ht
  | c :: cs, hB, t, ht => by
    rw [List.flatten_cons, List.length_append] at ht
    by_cases htc : t < c.length
    · refine ⟨0, by simp, t, by simpa using htc, by simp, ?_⟩
      rw [List.flatten_cons, List.getD_append _ _ _ _ htc]
      rfl
    · have hcs : cs ≠ [] := by
        rintro rfl
        simp at ht
        omega
      have hcB : c.length = B := by
        have := hB 0 (by simpa using List.length_pos_of_ne_nil hcs)
        simpa using this
      obtain ⟨i, hi, j, hj, he, hg⟩ := flatten_index (chs := cs)
        (fun i hi => by simpa using hB (i + 1) (by simpa using hi)) (t - c.length) (by omega)
      refine ⟨i + 1, by simpa using hi, j, by simpa using hj, ?_, ?_⟩
      · rw [Nat.mul_succ]
        omega
      · rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by omega)]
        simpa using hg

theorem foldl_acc {M : Type*} (l : List ℕ) (a : M) :
    l.foldl (fun a _ => a) a = a := by
  induction l generalizing a with
  | nil => rfl
  | cons j l ih => simp [List.foldl_cons, ih]

theorem foldl_zero_of {g : ℕ → ℕ → ℕ} (hz : ∀ k, g k 0 = 0) :
    ∀ L : List ℕ, L.foldl (fun c k => g k c) 0 = 0
  | [] => rfl
  | k :: L => by rw [List.foldl_cons, hz, foldl_zero_of hz L]

theorem foldr_cnt (f : ℕ → Bool) : ∀ (l : List ℕ) (s : ℕ),
    l.foldr (fun i s => Bool.rec (motive := fun _ => ℕ) s (Nat.succ s) (f i)) s =
      s + (l.filter f).length
  | [], s => rfl
  | x :: l, s => by
    rw [List.foldr_cons, foldr_cnt f l, List.filter_cons]
    cases f x
    · rfl
    · rw [ite_eq_left rfl, List.length_cons]
      rfl

theorem foldr_congr_mem {L : List ℕ} (f g : ℕ → ℕ) (h : ∀ c ∈ L, f c = g c) :
    L.foldr (fun c acc => f c ^^^ acc) 0 = L.foldr (fun c acc => g c ^^^ acc) 0 := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [List.foldr_cons, List.foldr_cons, h c List.mem_cons_self,
      ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]

theorem foldr_digits_inj (f f' : ℕ → ℕ) (n : ℕ) :
    ∀ s len, (∀ i, s ≤ i → i < s + len → f i < n ∧ f' i < n) →
      (List.range' s len).foldr (fun i acc => f i + n * acc) 0 =
        (List.range' s len).foldr (fun i acc => f' i + n * acc) 0 →
      ∀ i, s ≤ i → i < s + len → f i = f' i
  | _, 0, _, _, _, h1, h2 => absurd h2 (by omega)
  | s, len + 1, hlt, he, i, h1, h2 => by
    simp only [List.range'_succ, List.foldr_cons] at he
    have hs := hlt s le_rfl (by omega)
    have e1 : f s = f' s := by
      have := congrArg (· % n) he
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt hs.2] at this
      exact this
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact e1
    · rw [e1] at he
      have hn : 0 < n := by omega
      have e2 := Nat.eq_of_mul_eq_mul_left hn (Nat.add_left_cancel he)
      exact foldr_digits_inj f f' n (s + 1) len (fun j hj1 hj2 => hlt j (by omega) (by omega)) e2 i
        (by omega) (by omega)

theorem foldr_lcm_dvd_iff (a : Nat → Nat) (m : Nat) : ∀ l : List Nat,
    l.foldr (fun i s => Nat.lcm s (a i)) 1 ∣ m ↔ ∀ i ∈ l, a i ∣ m
  | [] => by simp
  | i :: l => by
    rw [List.foldr_cons, Nat.lcm_dvd_iff, foldr_lcm_dvd_iff a m l]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact and_comm

theorem forall_fin_of_all {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (i : Fin n) : p i = true := by
  have := List.all_eq_true.1 h i (List.mem_finRange i)
  exact this

theorem forall_mem_of_all {α : Type*} {l : List α} {p : α → Prop} [DecidablePred p]
    (h : l.all (fun a => decide (p a)) = true) : ∀ a ∈ l, p a :=
  fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)

theorem getD_append_length {α : Type*} (l : List α) (v d : α) :
    (l ++ [v]).getD l.length d = v := by
  simp

theorem getD_lt_of_all {l : List ℕ} {b x : ℕ} (hb : 0 < b) (h : ∀ y ∈ l, y < b) :
    l.getD x 0 < b := by
  rcases lt_or_ge x l.length with hx | hx
  · rw [List.getD_eq_getElem _ _ hx]
    exact h _ (List.getElem_mem hx)
  · rw [List.getD_eq_default _ _ hx]
    exact hb

theorem getD_ofFn8' (f : Fin 8 → ℤ) {j : ℕ} (hj : j < 8) : (List.ofFn f).getD j 0 = f ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]

theorem getD_tail' (B : List Nat) (i : Nat) : B.tail.getD i 0 = B.getD (i + 1) 0 := by
  cases B <;> simp

theorem getElem_of_ofFn {n : ℕ} {f : Fin n → ℕ} {L : List ℕ} (hL : L = List.ofFn f) (i : ℕ)
    (h : i < L.length) (hn : i < n) : L[i] = f ⟨i, hn⟩ := by
  subst hL
  simp

theorem ggE6t_getD_eq_getElem {α : Type*} (l : List α) (n : ℕ)
    (h : n < l.length) (d : α) : l.getD n d = l[n] := by
  induction l generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.getD_cons_succ, List.getElem_cons_succ]
      exact ih _ (by simpa using h)

theorem ggK1CBl_map_filter_eq {α β : Type*} (l : List α) (g : α → β)
    (q : β → Bool) :
    (l.map g).filter q = (l.filter (fun a => q (g a))).map g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons, List.filter_cons, ih]
      split <;> rfl

theorem ggK1Dn_range_succ_cons (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
  induction n with
  | zero => simp
  | succ n ih =>
      conv_lhs => rw [List.range_succ, ih]
      rw [List.cons_append]
      simp [List.range_succ, List.map_append]

theorem ggK1Dp_finRange_map_ofFn {γ : Type} {n : ℕ} (f : Fin n → γ) :
    (List.finRange n).map f = List.ofFn f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.finRange_succ, List.map_cons, List.map_map, ih, List.ofFn_succ]
      rfl

theorem k0lst_getD_set_ne {l : List ℕ} {i j : ℕ} (h : i ≠ j) (a d : ℕ) :
    (l.set i a).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne h]

theorem k0lst_getD_set_self {l : List ℕ} {i : ℕ} (h : i < l.length) (a d : ℕ) :
    (l.set i a).getD i d = a := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_self h]
  rfl

theorem kHK_getD_og {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem levTwoS3t_testBit_foldl_or : ∀ (l : List ℕ) (acc x : ℕ),
    (l.foldl (fun m y => m ||| (1 <<< y)) acc).testBit x = true →
      acc.testBit x = true ∨ x ∈ l := by
  intro l
  induction l with
  | nil => intro acc x h; exact Or.inl (by simpa using h)
  | cons y l ih =>
      intro acc x h
      rw [List.foldl_cons] at h
      rcases ih (acc ||| (1 <<< y)) x h with h1 | h2
      · rw [Nat.testBit_or] at h1
        rcases Bool.or_eq_true_iff.mp h1 with h1 | h1
        · exact Or.inl h1
        · refine Or.inr ?_
          have h2 := h1
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at h2
          exact (of_decide_eq_true h2).symm ▸ List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem y h2)

theorem listUp_from_t4 (F : ℕ → ℕ) : ∀ (k j : ℕ),
    Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => List.nil)
      (fun _ ih j => List.cons (F j) (ih (Nat.succ j))) k j = (List.range' j k).map F
  | 0, _ => rfl
  | k + 1, j => by
    rw [List.range'_succ, List.map_cons, ← listUp_from_t4 F k (j + 1)]

theorem list_eq_singleton' {l : List (ℕ × ℕ)} (hl : l.Nodup) (h : ∀ p, p ∈ l ↔ p = (1, 1)) :
    l = [(1, 1)] :=
  List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hl (List.nodup_singleton _)).2
    fun p => by rw [h, List.mem_singleton])

theorem list_ext_getD {x y : List ℤ} (hx : x.length = 8) (hy : y.length = 8)
    (h : ∀ j < 8, x.getD j 0 = y.getD j 0) : x = y := by
  apply List.ext_getElem (by omega)
  intro j h1 h2
  have := h j (by omega)
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem lw_zipWith_getD_of_lt (f : ℤ → ℤ → ℤ) (a b : List ℤ) {t : ℕ}
    (ha : t < a.length) (hb : t < b.length) :
    (List.zipWith f a b).getD t 0 = f (a.getD t 0) (b.getD t 0) := by
  have ht : t < (List.zipWith f a b).length := by
    rw [List.length_zipWith]; exact lt_min ha hb
  rw [List.getD_eq_getElem _ _ ht, List.getElem_zipWith,
    ← List.getD_eq_getElem a 0 ha, ← List.getD_eq_getElem b 0 hb]

theorem lwd_getD_range_map (f : ℕ → ℤ) {m i : ℕ} (hi : i < m) :
    ((List.range m).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem m11_lenRec {α : Type} (l : List α) :
    List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun _ _ ih => Nat.succ ih) l = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem map_eq_range {α β : Type} (l : List α) (f : α → β) (d : α) :
    l.map f = (List.range l.length).map fun i => f (l.getD i d) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h₁)]

theorem map_selfG {l : List Nat} {f : Nat → Nat} (h : l.map f = l) : ∀ x ∈ l, f x = x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.cons.injEq] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

theorem mb_getD_pair (L : List (Nat → Nat)) (a b : Nat → Nat) (l : Nat) :
    (L ++ [a, b]).getD l id = if l < L.length then L.getD l id
      else if l = L.length then a else if l = L.length + 1 then b else id := by
  by_cases h : l < L.length
  · rw [ite_eq_left h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left h]
  · rw [ite_eq_right h, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.not_lt.1 h)]
    obtain ⟨k, rfl⟩ : ∃ k, l = L.length + k := ⟨l - L.length, by omega⟩
    rw [Nat.add_sub_cancel_left]
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp

theorem mb_map_idxOf {α β : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hl : l.Nodup) (g : Nat → β) :
    l.map (fun v => g (l.idxOf v)) = (List.range l.length).map g := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [hl.idxOf_getElem]

theorem mem_of_append_eq {α : Type*} {l l' e : List α} {a : α} (h : l' = l ++ e)
    (ha : a ∈ l) : a ∈ l' := by
  rw [h]
  exact List.mem_append_left _ ha

theorem nodup_four {α : Type*} {a b c d : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c)
    (h5 : b ≠ d) (h6 : c ≠ d) : [a, b, c, d].Nodup := by
  simp [h1, h2, h3, h4, h5, h6]

theorem nodup_of_pairwise_lt {B : List ℕ} (h : B.Pairwise (· < ·)) : B.Nodup :=
  h.imp fun hab => ne_of_lt hab

theorem nodup_six {α : Type*} {a b c d e f : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d)
    (h4 : a ≠ e) (h5 : a ≠ f) (h6 : b ≠ c) (h7 : b ≠ d) (h8 : b ≠ e) (h9 : b ≠ f) (h10 : c ≠ d)
    (h11 : c ≠ e) (h12 : c ≠ f) (h13 : d ≠ e) (h14 : d ≠ f) (h15 : e ≠ f) :
    [a, b, c, d, e, f].Nodup := by
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem pairwise_le_of_adj {d : Nat} {g : Nat → Nat} (h : ∀ j, j + 1 < d → g j ≤ g (j + 1)) :
    ((List.range d).map g).Pairwise (· ≤ ·) := by
  have hm : ∀ i j, i ≤ j → j < d → g i ≤ g j := by
    intro i j hij hj
    induction j with
    | zero =>
      have : i = 0 := by omega
      rw [this]
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hij) with hij' | rfl
      · exact Nat.le_trans (ih (by omega) (by omega)) (h j hj)
      · exact Nat.le_refl _
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp_of_mem fun {i j} _ hj hij =>
    hm i j (Nat.le_of_lt hij) (List.mem_range.1 hj)

theorem pcy_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} {d : α} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem pkF_getD_finRange {α : Type} {N : ℕ} (f : Fin N → α) (d : α) {l : ℕ}
    (hl : l < N) : ((List.finRange N).map f).getD l d = f ⟨l, hl⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hl)]
  simp

lemma pww2_getD_range_map (D : ℕ) (F : ℕ → ℕ) (j : Fin D) :
    (((List.range D).map F).getD j.val 0) = F j.val := by
  have hlen : j.val < ((List.range D).map F).length := by simp
  rw [List.getD_eq_getElem _ 0 hlen, List.getElem_map]
  have hr : (List.range D)[j.val] = j.val := List.getElem_range (by simp)
  rw [hr]

theorem range_map_perm {d : Nat} {π : Nat → Nat} (hlt : ∀ j < d, π j < d)
    (hon : ∀ i < d, ∃ j < d, π j = i) : List.Perm ((List.range d).map π) (List.range d) := by
  have himg : (Finset.range d).image π = Finset.range d := by
    ext i
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hlt j hj
    · intro hi
      exact hon i hi
  have hinj : Set.InjOn π (Finset.range d) :=
    Finset.injOn_of_card_image_eq (by rw [himg])
  have hnd : ((List.range d).map π).Nodup :=
    List.Nodup.map_on (fun a ha b hb e => hinj (by simpa using ha) (by simpa using hb) e)
      List.nodup_range
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 fun i => ?_
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hlt j hj
  · exact hon i

theorem sorted_mergeSort_le (l : List ℕ) : (l.mergeSort fun a b => decide (a ≤ b)).Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
    (fun a b c hab hbc => by simp at *; omega) (fun a b => by simp; omega) l).imp
    (fun h => by simpa using h)

theorem split4₁₂ {α : Type*} (l : List α) (hl : l.length ≤ 12) :
    l = l.take 3 ++ ((l.drop 3).take 3 ++ ((l.drop 6).take 3 ++ (l.drop 9).take 3)) := by
  apply List.ext_getElem
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · intro i h₁ h₂
    simp only [List.getElem_append, List.getElem_take, List.getElem_drop, List.length_take,
      List.length_drop]
    split_ifs <;> congr 1 <;> omega

theorem tcr_getD_ofFn_nat {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    (List.ofFn f).getD j.val 0 = f j := by
  simp [List.getD_eq_getElem?_getD]

theorem two_of_length {m : List ℕ} (h : m.length = 2) : ∃ a b, m = [a, b] := by
  obtain ⟨a, m1, hm1, h1⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b, hm2⟩ := List.length_eq_one_iff.mp h1
  exact ⟨a, b, by rw [← hm1, hm2]⟩

end

end CFSG

end

namespace CFSG.StandardType

public theorem ggK1Dp_ofFn_filter_map {γ : Type} {n : ℕ} (f : Fin n → γ) (p : γ → Bool) :
    ((List.finRange n).filter (fun k => p (f k))).map f = (List.ofFn f).filter p := by
  rw [← ggK1CBl_map_filter_eq (List.finRange n) f p, ggK1Dp_finRange_map_ofFn]

end CFSG.StandardType

namespace CFSG.KC.GMS.SM

public theorem _root_.CFSG.StandardType.GGK0ExcCentreU.lk0xpa4p_getD_mem {L : List Nat} {i : Nat} (hi : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

end CFSG.KC.GMS.SM

namespace CFSG.StandardType

public theorem ggK1Dn_filter_range_getD_length (l : List ℕ) :
    ((List.range l.length).filter (fun k => decide (0 < l.getD k 0))).length =
      (l.filter (fun a => decide (a ≠ 0))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.length_cons, ggK1Dn_range_succ_cons t.length, List.filter_cons]
      have hmap : ((List.range t.length).map Nat.succ).filter
            (fun k => decide (0 < (a :: t).getD k 0))
          = ((List.range t.length).filter (fun j => decide (0 < t.getD j 0))).map Nat.succ := by
        rw [List.filter_map]
        apply congrArg (List.map Nat.succ)
        apply List.filter_congr
        intro j _
        simp [Function.comp_apply]
      by_cases hp : 0 < a
      · have ha' : a ≠ 0 := Nat.pos_iff_ne_zero.mp hp
        rw [ite_eq_left (by simpa using hp), List.length_cons, hmap, List.length_map, ih,
          List.filter_cons, ite_eq_left (by simp [ha']), List.length_cons]
      · have ha : a = 0 := by omega
        rw [ite_eq_right (by simpa using hp), hmap, List.length_map, ih,
          List.filter_cons, ite_eq_right (by simp [ha])]

end CFSG.StandardType

namespace CFSG.KC.O8.Mat

public theorem bit_eq (v c : Nat) :
    Nat.beq (Nat.land (Nat.shiftRight v c) 1) 1 = v.testBit c := by
  change ((v >>> c) &&& 1 == 1) = _
  rw [Nat.testBit, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (v >>> c) with h | h <;> simp [h]

end CFSG.KC.O8.Mat

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.Twin1711.Sp0K

public theorem getD_map' {α β : Type} (f : α → β) (l : List α) (n : ℕ) (d : α) :
    (l.map f).getD n (f d) = f (l.getD n d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> simp

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.Twin1711.Sp0K
