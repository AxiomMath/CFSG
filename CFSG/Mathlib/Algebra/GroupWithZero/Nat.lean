module

public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Fin.Basic
public import Init.Core
public import Init.Data.Bool
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.Count
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.TakeDrop
public import Init.Data.List.TakeDrop
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Algebra.NeZero

/-!
# Supplementary lemmas for `Mathlib.Algebra.GroupWithZero.Nat`

Lemmas about notions from `Mathlib.Algebra.GroupWithZero.Nat` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem finOfNat_lt {n : Nat} [NeZero n] {b : Nat} (hb : b < n) :
    Fin.ofNat n b = (⟨b, hb⟩ : Fin n) :=
  Fin.ext (by simp [Nat.mod_eq_of_lt hb])

theorem fin_zero_ne_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (0 : Fin n) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem foldr_addV (g : Nat → Nat) (l : List Nat) (s : Nat) :
    l.foldr (fun d s => Nat.add s (g d)) s = s + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, ih]
    simp only [List.map_cons, List.sum_cons, Nat.add_eq]
    omega

theorem rec_add (F : ℕ → ℕ) : ∀ k,
    Nat.rec (motive := fun _ => ℕ) 0 (fun l ih2 => Nat.add (F l) ih2) k = ((List.range k).map F).sum
  | 0 => rfl
  | k + 1 => by
    change F k + Nat.rec (motive := fun _ => ℕ) 0 (fun l ih2 => Nat.add (F l) ih2) k = _
    rw [rec_add F k, List.range_succ, List.map_append, List.sum_append]
    simp [Nat.add_comm]

theorem sum_flatMap {α β : Type*} (f : α → List β) (g : β → ℕ) :
    ∀ l : List α, ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap f g l, List.map_cons,
      List.sum_cons]

theorem sum_flatMap_map {α β : Type} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

section

theorem foldl_addS {α : Type} (g : α → Nat) : ∀ (L : List α) (a : Nat),
    L.foldl (fun c x => c + g x) a = a + (L.map g).sum
  | [], a => by simp
  | x :: L, a => by
    rw [List.foldl_cons, foldl_addS g L, List.map_cons, List.sum_cons]
    omega

theorem ggK1Dn_eq_zero_of_sum_eq_zero {l : List ℕ} (h : l.sum = 0) :
    ∀ a ∈ l, a = 0 := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons b t ih =>
      intro a ha
      simp only [List.sum_cons] at h
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · omega
      · exact ih (by omega) a ha

theorem ggK1On_sum_eq_headD_add_sum_tail (m : List ℕ) :
    m.sum = m.headD 0 + m.tail.sum := by
  cases m <;> rfl

theorem mem_le_sum {m : List ℕ} {x : ℕ} (hx : x ∈ m) : x ≤ m.sum := by
  induction m with
  | nil => simp at hx
  | cons y ys ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := ih hx; omega

lemma pxe_foldl_add (l : List ℕ) : l.foldl (· + ·) 0 = l.sum := by
  have h : ∀ a : ℕ, l.foldl (· + ·) a = a + l.sum := by
    induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; rw [List.foldl_cons, List.sum_cons, ih (a + x), Nat.add_assoc]
  simpa using h 0

theorem sum_ite_eq_countP {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P] :
    (L.map fun h => if P h then 1 else 0).sum = L.countP fun h => decide (P h) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : P a <;> simp [h, Nat.add_comm]

theorem sum_take_le (CS : List ℕ) (a : ℕ) : (CS.take a).sum ≤ CS.sum := by
  conv_rhs => rw [← List.take_append_drop a CS]
  rw [List.sum_append]
  omega

theorem sum_take_mono (CS : List ℕ) {a b : ℕ} (h : a ≤ b) :
    (CS.take a).sum ≤ (CS.take b).sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.sum_append]
  omega

theorem sum_two {w₀ w₁ : List (Array Nat)}
    {C₀ C₁ : Array (Array Nat) × Array Nat × Array Nat} {s : Nat}
    (h : C₀.1.size + C₁.1.size = s) : ([(w₀, C₀), (w₁, C₁)].map fun c => c.2.1.size).sum = s := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact h

theorem tara_sum_eq_length (ds : List ℕ) (h : ∀ x ∈ ds, x = 1) :
    ds.sum = ds.length := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    have hx : x = 1 := h x (by simp)
    have hxs : ∀ y ∈ xs, y = 1 := fun y hy => h y (by simp [hy])
    simp [hx, ih hxs, Nat.add_comm]

lemma val_ofNat_lt (n : ℕ) [NeZero n] (m : ℕ) (hm : m < n) :
    (Fin.ofNat n m).val = m := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hm]

section

variable {n : ℕ} [NeZero n]

theorem singerUG_two_ne_one (hn : 3 ≤ n) : (2 : Fin n) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  change 2 % n = 1 % n at this
  rw [Nat.mod_eq_of_lt (by omega : 2 < n), Nat.mod_eq_of_lt (by omega : 1 < n)] at this
  omega

theorem singerUG_two_ne_zero (hn : 3 ≤ n) : (2 : Fin n) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  change 2 % n = 0 at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

end

end

end CFSG

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10TwoGen.Core

public lemma ofNat_ne (n : ℕ) [NeZero n] (a b : ℕ) (ha : a < n) (hb : b < n)
    (hab : a ≠ b) : Fin.ofNat n a ≠ Fin.ofNat n b := by
  intro h
  have := congrArg Fin.val h
  rw [val_ofNat_lt n a ha, val_ofNat_lt n b hb] at this
  exact hab this

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10TwoGen.Core
