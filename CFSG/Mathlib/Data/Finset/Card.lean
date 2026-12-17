module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Count
public import Mathlib.Order.Interval.Finset.Nat
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Data.Nat.ModEq

/-!
# Supplementary lemmas for `Mathlib.Data.Finset.Card`

Lemmas about notions from `Mathlib.Data.Finset.Card` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_filter_add (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) :
    ((Finset.range (a + b)).filter P).card =
      ((Finset.range a).filter P).card + ((Finset.range b).filter fun i => P (a + i)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_range_add]

theorem card_filter_range (n : ℕ) (P : ℕ → Bool) :
    ((Finset.range n).filter fun j => P j = true).card = ((List.range n).filter P).length := by
  rw [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]
  simp

theorem card_filter_range_eq_countP (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range n).filter p).card = (List.range n).countP fun i => decide (p i) := by
  rw [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card, List.countP_eq_length_filter]

open Finset in
theorem card_inter_of_symmDiff {α β : Finset (Fin 8)} (ha : α.card = 4) (hb : β.card = 4)
    (h : (symmDiff α β).card = 4) : (α ∩ β).card = 2 := by
  rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff] at h
  have h1 := card_sdiff_add_card_inter α β
  have h2 := card_sdiff_add_card_inter β α
  rw [inter_comm] at h2
  omega

theorem card_range_filter_eq (p : ℕ → Bool) (n : ℕ) :
    ((Finset.range n).filter fun d => p d = true).card = ((List.range n).filter p).length := by
  rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]
  congr 1

theorem collAux_card_filter (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.range n).filter P).card = ((List.range n).filter fun q => decide (P q)).length := by
  rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]

theorem countP_range (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = ((Finset.range n).filter fun k => p k = true).card := by
  have h := Nat.count_eq_card_filter_range (fun k => p k = true) n
  rw [Nat.count] at h
  rw [← h]
  simp only [Bool.decide_eq_true]

theorem exists_notMem_of_card_lt {n : ℕ} (S : Finset (Fin n)) (h : S.card < n) :
    ∃ x : Fin n, x ∉ S := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := S) (t := Finset.univ) (by rw [Finset.card_univ, Fintype.card_fin]; exact h)
  exact ⟨x, hx⟩

theorem exists_pair_of_mem {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 2) {a : α}
    (ha : a ∈ s) : ∃ b, b ≠ a ∧ s = {a, b} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨y, hxy.symm, rfl⟩
  · exact ⟨x, hxy, Finset.pair_comm _ _⟩

theorem exists_two_not_mem {m : ℕ} (X : Finset (Fin m)) (hX : X.card + 2 ≤ m) :
    ∃ p q : Fin m, p ∉ X ∧ q ∉ X ∧ p ≠ q := by
  have h1 : (Finset.univ \ X).card = m - X.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin]
  have h2 : 1 < (Finset.univ \ X).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h2
  exact ⟨p, q, (Finset.mem_sdiff.1 hp).2, (Finset.mem_sdiff.1 hq).2, hpq⟩

theorem len_filter_range (n : Nat) (q : Nat → Bool) :
    ((List.range n).filter q).length = ((Finset.range n).filter fun c => q c = true).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]

section

open Finset
variable {n : ℕ}

theorem countP_range_eq_card (p : ℕ → Bool) :
    (List.range n).countP p = ((Finset.range n).filter fun i => p i = true).card := by
  rw [Finset.card_filter]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ]
    simp [List.countP_cons]

end

section

open scoped Classical
open Finset
variable {L : Type} [Field L]

omit [Field L] in
theorem card_filter_eq_count {ι : Type} [Fintype ι] (f : ι → L) (a : L) :
    (univ.filter fun i => f i = a).card = Multiset.count a (univ.val.map f) := by
  rw [Multiset.count_map, Finset.card, Finset.filter_val]
  congr 1
  apply Multiset.filter_congr
  intro i _
  exact eq_comm

end

section

theorem card_nodePair {m : ℕ} (i : Fin m) :
    ({i.castSucc, i.succ} : Finset (Fin (m + 1))).card = 2 :=
  Finset.card_pair (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne

theorem dvd_of_shift_card_one {n d : ℕ} {J : Finset ℕ} (hJ : J.card = 1)
    (hJn : ∀ i ∈ J, i < n) (hshift : J.image (fun i => (i + d) % n) = J) : n ∣ d := by
  classical
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hJ
  have hj : j < n := hJn j (Finset.mem_singleton_self j)
  have hjd : (j + d) % n = j := by simpa using hshift
  have h1 : (j + d) % n = (j + 0) % n := by rw [hjd, add_zero, Nat.mod_eq_of_lt hj]
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' j h1)

open Finset in
theorem exists_eq_erase {α : Type*} [DecidableEq α] {Z V : Finset α} {n : ℕ}
    (hZ : Z.card = n + 1) (hV : V.card = n) (hVZ : V ⊆ Z) : ∃ p ∈ Z, V = Z.erase p := by
  obtain ⟨p, hp⟩ := card_eq_one.mp (show (Z \ V).card = 1 by
    have := card_sdiff_of_subset hVZ
    omega)
  have hpm : p ∈ Z \ V := by rw [hp]; exact mem_singleton_self p
  refine ⟨p, (mem_sdiff.mp hpm).1, ?_⟩
  ext y
  constructor
  · intro hy
    refine mem_erase.mpr ⟨fun h => (mem_sdiff.mp hpm).2 (h ▸ hy), hVZ hy⟩
  · intro hy
    obtain ⟨hne, hyZ⟩ := mem_erase.mp hy
    by_contra hyV
    have : y ∈ Z \ V := mem_sdiff.mpr ⟨hyZ, hyV⟩
    rw [hp, mem_singleton] at this
    exact hne this

theorem exists_finset_pair_inter_two {m : ℕ} (hm : 6 ≤ m) :
    ∃ α β : Finset (Fin m), α.card = 4 ∧ β.card = 4 ∧ (α ∩ β).card = 2 := by
  let f : Fin 6 ↪ Fin m := ⟨fun i => ⟨i.val, by omega⟩, fun i j hij => Fin.ext (by
    have := congrArg Fin.val hij
    simpa using this)⟩
  refine ⟨({0, 1, 2, 3} : Finset (Fin 6)).map f, ({0, 1, 4, 5} : Finset (Fin 6)).map f, ?_, ?_, ?_⟩
  · rw [Finset.card_map]
    decide
  · rw [Finset.card_map]
    decide
  · rw [← Finset.map_inter, Finset.card_map]
    decide

open Finset in
theorem inter_subset_or_subset_union {α : Type*} [DecidableEq α] {r : ℕ}
    {a b e : Finset α} (he : e.card = r) (hab : (a ∩ b).card + 1 = r)
    (hea : r ≤ (e ∩ a).card + 1) (heb : r ≤ (e ∩ b).card + 1) :
    a ∩ b ⊆ e ∨ e ⊆ a ∪ b := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨t, ht, hte⟩ := not_subset.mp h
  have h₁ : (e ∩ (a ∩ b)).card < (a ∩ b).card :=
    card_lt_card ⟨inter_subset_right, fun hs => hte (mem_inter.mp (hs ht)).1⟩
  have h₂ := card_union_add_card_inter (e ∩ a) (e ∩ b)
  rw [← inter_union_distrib_left, ← inter_inter_distrib_left] at h₂
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))

theorem pc_not_disjoint {α β : Finset (Fin 5)} (hα : α.card = 4) (hβ : β.card = 4) :
    ¬ Disjoint α β := by
  intro hd
  have h1 := Finset.card_union_of_disjoint hd
  have h2 := Finset.card_le_univ (α ∪ β)
  simp only [Fintype.card_fin] at h2
  omega

theorem plh_card_three {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 := by
  classical
  calc ({a, b, c} : Finset α).card
      ≤ ({b, c} : Finset α).card + 1 := Finset.card_insert_le a _
    _ ≤ (({c} : Finset α).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le b _) 1
    _ ≤ 3 := by simp

section

variable {α : Type*} [DecidableEq α]

theorem pos_card_four {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

end

end

end CFSG

end

namespace CFSG.ClassicalInvolution.Q3.Johnson
open Finset

public theorem star_or_top {κ α : Type*} [DecidableEq α] {r : ℕ} (W : Finset κ)
    (hW : 1 < W.card) (A : κ → Finset α) (hA : ∀ x ∈ W, (A x).card = r)
    (hAA : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → (A x ∩ A y).card + 1 = r) :
    (∃ R : Finset α, R.card + 1 = r ∧ ∀ x ∈ W, R ⊆ A x) ∨
      ∃ Z : Finset α, Z.card = r + 1 ∧ ∀ x ∈ W, A x ⊆ Z := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := one_lt_card.mp hW
  have hI := hAA x₀ hx₀ y₀ hy₀ hxy
  have hge : ∀ x ∈ W, ∀ y ∈ W, r ≤ (A x ∩ A y).card + 1 := by
    intro x hx y hy
    by_cases hxy : x = y
    · rw [hxy, inter_self, hA y hy]
      omega
    · exact (hAA x hx y hy hxy).ge
  by_cases hstar : ∀ x ∈ W, A x₀ ∩ A y₀ ⊆ A x
  · exact Or.inl ⟨_, hI, hstar⟩
  right
  obtain ⟨d, hd, hdI⟩ : ∃ d ∈ W, ¬A x₀ ∩ A y₀ ⊆ A d := by
    by_contra hcon
    exact hstar fun d hd => Classical.byContradiction fun hd' => hcon ⟨d, hd, hd'⟩
  have hdich : ∀ e ∈ W, A x₀ ∩ A y₀ ⊆ A e ∨ A e ⊆ A x₀ ∪ A y₀ := fun e he =>
    inter_subset_or_subset_union (hA e he) hI (hge e he x₀ hx₀) (hge e he y₀ hy₀)
  have hdZ : A d ⊆ A x₀ ∪ A y₀ := (hdich d hd).resolve_left hdI
  refine ⟨A x₀ ∪ A y₀, ?_, fun e he => ?_⟩
  · have := card_union_add_card_inter (A x₀) (A y₀)
    rw [hA x₀ hx₀, hA y₀ hy₀] at this
    omega
  rcases hdich e he with hIe | hZe
  · by_contra heZ
    have h₁ : A e ∩ (A x₀ ∪ A y₀) = A x₀ ∩ A y₀ := by
      refine (eq_of_subset_of_card_le (subset_inter hIe inter_subset_union) ?_).symm
      have := card_lt_card (⟨inter_subset_left, fun h => heZ fun x hx => (mem_inter.mp (h hx)).2⟩ :
        A e ∩ (A x₀ ∪ A y₀) ⊂ A e)
      rw [hA e he] at this
      omega
    have h₂ : (A e ∩ A d).card < (A x₀ ∩ A y₀).card :=
      calc (A e ∩ A d).card ≤ (A x₀ ∩ A y₀ ∩ A d).card := card_le_card fun x hx => by
            have hx' := mem_inter.mp hx
            have : x ∈ A e ∩ (A x₀ ∪ A y₀) := mem_inter.mpr ⟨hx'.1, hdZ hx'.2⟩
            rw [h₁] at this
            exact mem_inter.mpr ⟨this, hx'.2⟩
        _ < (A x₀ ∩ A y₀).card :=
          card_lt_card ⟨inter_subset_left, fun h => hdI fun x hx => (mem_inter.mp (h hx)).2⟩
    have := hge e he d hd
    omega
  · exact hZe

end CFSG.ClassicalInvolution.Q3.Johnson
