module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.NormNum.Ineq

/-!
# Supplementary lemmas for `Mathlib.Data.Fin.Basic`

Lemmas about notions from `Mathlib.Data.Fin.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem castAdd_ne_natAdd {n : ℕ} (a b : Fin n) : Fin.castAdd n a ≠ Fin.natAdd n b := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  omega

theorem castAdd_ne_natAdd' {m₁ m₂ : ℕ} (a : Fin m₁) (b : Fin m₂) :
    Fin.castAdd m₂ a ≠ Fin.natAdd m₁ b := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  have := a.isLt
  omega

theorem eq_cases_of_card_two {n : ℕ} (hn : n = 2) {a b : Fin n} (hab : a ≠ b) (j : Fin n) :
    j = a ∨ j = b := by
  have hj := j.2
  have n01 : a.val ≠ b.val := fun e => hab (Fin.ext e)
  by_contra hcon
  push Not at hcon
  have a1 : j.val ≠ a.val := fun e => hcon.1 (Fin.ext e)
  have a2 : j.val ≠ b.val := fun e => hcon.2 (Fin.ext e)
  omega

theorem exists_cover_two {s : ℕ} (P : Fin s → Prop)
    (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → P a → P b → P c → False) (i₀ : Fin s) :
    ∃ j₁ j₂, ∀ i, P i → i = j₁ ∨ i = j₂ := by
  by_cases h1 : ∃ a, P a
  · obtain ⟨a, ha⟩ := h1
    by_cases h2 : ∃ b, P b ∧ b ≠ a
    · obtain ⟨b, hb, hba⟩ := h2
      refine ⟨a, b, fun i hi => ?_⟩
      by_contra hne
      push Not at hne
      exact h a b i (Ne.symm hba) (Ne.symm hne.1) (Ne.symm hne.2) ha hb hi
    · refine ⟨a, a, fun i hi => ?_⟩
      by_contra hne
      push Not at hne
      exact h2 ⟨i, hi, hne.1⟩
  · exact ⟨i₀, i₀, fun i hi => absurd ⟨i, hi⟩ h1⟩

theorem exists_fin_ne {n : ℕ} (hn : 4 ≤ n) (a b c d : Fin (n + 1)) :
    ∃ k : Fin (n + 1), k ≠ a ∧ k ≠ b ∧ k ≠ c ∧ k ≠ d := by
  classical
  have h : ({a, b, c, d} : Finset (Fin (n + 1))).card <
      (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_four (by omega)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2⟩

theorem exists_ne3 {n : ℕ} (hn : 3 ≤ n) (a b c : Fin (n + 1)) :
    ∃ k : Fin (n + 1), k ≠ a ∧ k ≠ b ∧ k ≠ c := by
  classical
  have h : ({a, b, c} : Finset (Fin (n + 1))).card < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_three (by omega)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2.1, hk.2.2⟩

theorem exists_ne4 (a b c d : Fin 8) :
    ∃ k : Fin 8, k ≠ a ∧ k ≠ b ∧ k ≠ c ∧ k ≠ d := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin 8)) ⊆ {a, b, c, d} := by
    intro k _
    by_cases ha : k = a
    · simp [ha]
    by_cases hb : k = b
    · simp [hb]
    by_cases hc : k = c
    · simp [hc]
    have := h k ha hb hc
    simp [this]
  have h1 := Finset.card_le_card hsub
  have h2 : ({a, b, c, d} : Finset (Fin 8)).card ≤ 4 := Finset.card_le_four
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem exists_ne_ne {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) : ∃ j : Fin n, j ≠ a ∧ j ≠ b := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := fun j _ => by
    by_cases hja : j = a
    · simp [hja]
    · simp [h j hja]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have h2 := Finset.card_le_two (a := a) (b := b)
  omega

theorem exists_ne_of_two_le {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : ∃ i : Fin n, i ≠ j := by
  by_cases h : j.val = 0
  · refine ⟨⟨1, by omega⟩, fun e => ?_⟩
    rw [← e] at h
    exact one_ne_zero h
  · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩

theorem exists_ne_three {m : ℕ} (hm : 4 ≤ m) (a b c : Fin m) :
    ∃ x : Fin m, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, b, c} : Finset (Fin m))) (t := Finset.univ)
    (by rw [Finset.card_univ, Fintype.card_fin]
        exact Finset.card_le_three.trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  exact ⟨i, hi.1, hi.2.1, hi.2.2⟩

theorem exists_ne_three_fin {m : ℕ} (hm : 4 ≤ m) (i j k : Fin m) :
    ∃ g : Fin m, i ≠ g ∧ j ≠ g ∧ k ≠ g := by
  classical
  have hcard : 0 < ((Finset.univ : Finset (Fin m)) \ {i, j, k}).card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) {i, j, k}
    have h2 : ((Finset.univ : Finset (Fin m)) ∩ {i, j, k}).card ≤ 3 := by
      rw [Finset.univ_inter]
      exact Finset.card_le_three
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨g, hg⟩ := Finset.card_pos.1 hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hg
  exact ⟨g, fun e => hg.1 e.symm, fun e => hg.2.1 e.symm, fun e => hg.2.2 e.symm⟩

theorem exists_ne_two {n : ℕ} (hn : 2 ≤ n) (a b : Fin (n + 1)) :
    ∃ m : Fin (n + 1), m ≠ a ∧ m ≠ b := by
  have hcard : ({a, b} : Finset (Fin (n + 1))).card <
      (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_two (by omega)
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  exact ⟨m, hm.1, hm.2⟩

theorem exists_one_ne {N : ℕ} (hN : 3 ≤ N) (i j : Fin N) : ∃ k : Fin N, i ≠ k ∧ j ≠ k := by
  classical
  have hcard : 0 < ((Finset.univ.erase i).erase j).card := by
    have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase i) (a := j)
    have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin N))) (a := i)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
  exact ⟨k, Ne.symm hk.2, Ne.symm hk.1⟩

theorem exists_simple_entry {α : Type*} {r : Fin 3 → α} (hinj : ¬ Function.Injective r)
    (hconst : ∃ i j, r i ≠ r j) : ∃ i₀, ∀ j, j ≠ i₀ → r j ≠ r i₀ := by
  by_cases h01 : r 0 = r 1
  · by_cases h02 : r 0 = r 2
    · exfalso
      obtain ⟨i, j, hij⟩ := hconst
      apply hij
      fin_cases i <;> fin_cases j <;> simp_all
    · refine ⟨2, fun j hj => ?_⟩
      fin_cases j
      · exact h02
      · show r 1 ≠ r 2
        rw [← h01]
        exact h02
      · exact absurd rfl hj
  · by_cases h02 : r 0 = r 2
    · refine ⟨1, fun j hj => ?_⟩
      fin_cases j
      · exact h01
      · exact absurd rfl hj
      · show r 2 ≠ r 1
        rw [← h02]
        exact h01
    · by_cases h12 : r 1 = r 2
      · refine ⟨0, fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · exact fun h => h01 h.symm
        · show r 2 ≠ r 0
          rw [← h12]
          exact fun h => h01 h.symm
      · exfalso
        apply hinj
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem exists_three_distinct {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : ∃ i j : Fin n, i ≠ k ∧ j ≠ k ∧ i ≠ j := by
  have hcard : 2 ≤ ((Finset.univ : Finset (Fin n)).erase k).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hcard
  exact ⟨i, j, Finset.ne_of_mem_erase hi, Finset.ne_of_mem_erase hj, hij⟩

open Finset in
set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem exists_three_ne_of_four_le {m : ℕ} (hm : 4 ≤ m) (i : Fin m) :
    ∃ r₁ r₂ r₃ : Fin m, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ r₁ ≠ i ∧ r₂ ≠ i ∧ r₃ ≠ i := by
  classical
  have hcard : 3 ≤ #(({i} : Finset (Fin m))ᶜ) := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    omega
  obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp ht3
  have hne : ∀ r ∈ ({r₁, r₂, r₃} : Finset (Fin m)), r ≠ i := by
    intro r hr
    simpa using hts hr
  exact ⟨r₁, r₂, r₃, h12, h13, h23, hne _ (by simp), hne _ (by simp), hne _ (by simp)⟩

theorem exists_tree {T : Type*} {r : ℕ} (N : Fin r → T → Prop) (E : Fin r → T → T → Prop)
    (par : Fin r → Fin r) (dep : Fin r → ℕ) (k₀ : Fin r)
    (hlt : ∀ k, k ≠ k₀ → dep (par k) < dep k)
    (hf : ∀ k, k ≠ k₀ → ∀ t, N (par k) t → ∃ t', N k t' ∧ E k t t')
    {t₀ : T} (h₀ : N k₀ t₀) :
    ∃ ρ : Fin r → T, ρ k₀ = t₀ ∧ (∀ k, N k (ρ k)) ∧ ∀ k, k ≠ k₀ → E k (ρ (par k)) (ρ k) := by
  classical
  choose g hg using hf
  have key : ∀ d : ℕ, ∃ ρ : Fin r → T, ρ k₀ = t₀ ∧ ∀ k, (k = k₀ ∨ dep k < d) →
      N k (ρ k) ∧ (k ≠ k₀ → E k (ρ (par k)) (ρ k)) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun _ => t₀, rfl, fun k hk => ?_⟩
      rcases hk with rfl | hk
      · exact ⟨h₀, fun h => absurd rfl h⟩
      · exact absurd hk (Nat.not_lt_zero _)
    | succ d ih =>
      obtain ⟨ρ, hρ0, hρ⟩ := ih
      have hpar : ∀ k, k ≠ k₀ → dep k = d → N (par k) (ρ (par k)) := by
        intro k hk hd
        by_cases hp : par k = k₀
        · exact (hρ _ (Or.inl hp)).1
        · exact (hρ _ (Or.inr (hd ▸ hlt k hk))).1
      let ρ' : Fin r → T := fun k =>
        if h : k ≠ k₀ ∧ dep k = d then g k h.1 (ρ (par k)) (hpar k h.1 h.2) else ρ k
      have hold : ∀ k, ¬ (k ≠ k₀ ∧ dep k = d) → ρ' k = ρ k := fun k h =>
        dite_eq_right_of_eq_false (eq_false h)
      have hnew : ∀ k (h : k ≠ k₀ ∧ dep k = d),
          ρ' k = g k h.1 (ρ (par k)) (hpar k h.1 h.2) := fun k h => dite_eq_left_of_eq_true (eq_true h)
      have hpold : ∀ k, k ≠ k₀ → dep k ≤ d → ρ' (par k) = ρ (par k) := by
        intro k hk0 hkd
        apply hold
        rintro ⟨-, hpd⟩
        have := hlt k hk0
        omega
      refine ⟨ρ', by rw [hold k₀ (fun h => h.1 rfl)]; exact hρ0, fun k hk => ?_⟩
      by_cases hk' : k ≠ k₀ ∧ dep k = d
      · rw [hnew k hk', hpold k hk'.1 hk'.2.le]
        exact ⟨(hg k hk'.1 _ _).1, fun _ => (hg k hk'.1 _ _).2⟩
      · rw [hold k hk']
        have hk'' : k = k₀ ∨ dep k < d := by
          by_cases hk0 : k = k₀
          · exact Or.inl hk0
          · right
            have hne : dep k ≠ d := fun e => hk' ⟨hk0, e⟩
            rcases hk with h | h
            · exact absurd h hk0
            · omega
        refine ⟨(hρ k hk'').1, fun hk0 => ?_⟩
        rw [hpold k hk0 (hk''.resolve_left hk0).le]
        exact (hρ k hk'').2 hk0
  obtain ⟨ρ, hρ0, hρ⟩ := key (Finset.univ.sup dep + 1)
  have hall : ∀ k, k = k₀ ∨ dep k < Finset.univ.sup dep + 1 := fun k =>
    Or.inr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ k)))
  exact ⟨ρ, hρ0, fun k => (hρ k (hall k)).1, fun k hk => (hρ k (hall k)).2 hk⟩

theorem exists_two_ne_ne {m : ℕ} (hm : 4 ≤ m) (c₁ c₂ : Fin m) :
    ∃ i j : Fin m, i ≠ j ∧ i ≠ c₁ ∧ i ≠ c₂ ∧ j ≠ c₁ ∧ j ≠ c₂ := by
  have hcard : 1 < ((Finset.univ.erase c₁).erase c₂).card := by
    rw [Finset.card_erase_eq_ite, Finset.card_erase_eq_ite, Finset.card_univ,
      Fintype.card_fin]
    split_ifs <;> omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  have hi2 : i ≠ c₂ ∧ i ∈ Finset.univ.erase c₁ := Finset.mem_erase.mp hi
  have hj2 : j ≠ c₂ ∧ j ∈ Finset.univ.erase c₁ := Finset.mem_erase.mp hj
  exact ⟨i, j, hij, (Finset.mem_erase.mp hi2.2).1, hi2.1,
    (Finset.mem_erase.mp hj2.2).1, hj2.1⟩

theorem exists_two_outside (a b x w : Fin 7) :
    ∃ y z : Fin 7, y ≠ z ∧ y ≠ a ∧ y ≠ b ∧ y ≠ x ∧ y ≠ w ∧ z ≠ a ∧ z ≠ b ∧ z ≠ x ∧ z ≠ w := by
  classical
  have hc : 1 < (Finset.univ \ {a, b, x, w} : Finset (Fin 7)).card := by
    have h4 : ({a, b, x, w} : Finset (Fin 7)).card ≤ 4 := Finset.card_le_four
    rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin, Finset.inter_univ]
    omega
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp hc
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hy hz
  exact ⟨y, z, hyz, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩

theorem fin8_cases {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ x, P x := by
  intro x
  fin_cases x <;> assumption

theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

theorem fin_two_injective {α : Type*} {f : Fin 2 → α} (h : f 0 ≠ f 1) : Function.Injective f := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab h
  · exact absurd hab.symm h
  · rfl

theorem forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ j, P j := by
  intro j
  fin_cases j
  exacts [h0, h1, h2]

theorem injective_fin_three {α : Type*} {f : Fin 3 → α} (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2)
    (h12 : f 1 ≠ f 2) : Function.Injective f := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h12 | exact absurd hij.symm h12

theorem iterate_two_of_iterate_four : ∀ π : Fin 3 → Fin 3, Function.Injective π →
    (∀ i, π (π (π (π i))) = i) → ∀ i, π (π i) = i := by decide

theorem ne_of_apply_ne' {m : ℕ} {v w : Fin m → ℤ} (k : Fin m) (h : v k ≠ w k) : v ≠ w :=
  fun e => h (congrFun e k)

theorem ofNat_val (k : Fin 8) : Fin.ofNat 8 k.1 = k := by
  apply Fin.ext
  simp

theorem planeVec_ext {R : Type} {u w : Fin 2 → R} (h0 : u 0 = w 0) (h1 : u 1 = w 1) : u = w := by
  funext i; fin_cases i
  · exact h0
  · exact h1

theorem swap_ne_self {n : ℕ} (i : Fin n ⊕ Fin n) : Sum.swap i ≠ i := by
  rcases i with j | j <;> simp

theorem uniFour_exists_ne_ne (a b : Fin 4) : ∃ k : Fin 4, k ≠ a ∧ k ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

theorem vec2_ext {α : Type*} {v w : Fin 2 → α} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem vec3_ext {F : Type} {x y : Fin 3 → F} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) : x = y := by
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

theorem vget_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) (i : Fin m) : (Vector.ofFn f).get i = f i := by
  simp [Vector.get]
  rfl

theorem yFinOfNat_eq {n : ℕ} (h : n < 10) : (Fin.ofNat 10 n) = ⟨n, h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

section

variable {d : ℕ}

theorem exists_ne_six (hd : 7 ≤ d) (a b c e f g : Fin d) :
    ∃ x : Fin d, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ e ∧ x ≠ f ∧ x ≠ g := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin d)) ⊆ {a, b, c, e, f, g} := by
    intro x _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have := h x
    tauto
  have := (Finset.card_le_card hsub).trans Finset.card_le_six
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

end

section

variable {n : ℕ}

theorem exists_ne_four (hn : 5 ≤ n) (a b c d : Fin n) :
    ∃ g : Fin n, g ≠ a ∧ g ≠ b ∧ g ≠ c ∧ g ≠ d := by
  classical
  obtain ⟨g, -, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {a, b, c, d}) (t := Finset.univ)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact lt_of_le_of_lt Finset.card_le_four (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
  exact ⟨g, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2⟩

theorem exists_pair_ne_fin (hn : 3 ≤ n) (k : Fin n) : ∃ i j : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  by_cases h0 : k.val = 0
  · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff, h0]
  · by_cases h1 : k.val = 1
    · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff, h1]
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> omega

theorem exists_two (hn : 4 ≤ n) (i j : Fin n) :
    ∃ l m : Fin n, l ≠ i ∧ l ≠ j ∧ m ≠ i ∧ m ≠ j ∧ l ≠ m := by
  classical
  set S : Finset (Fin n) := ((Finset.univ : Finset (Fin n)).erase i).erase j with hS
  have hcard : 2 ≤ S.card := by
    have h1 : n - 1 ≤ ((Finset.univ : Finset (Fin n)).erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h2 : ((Finset.univ : Finset (Fin n)).erase i).card - 1 ≤ S.card := by
      rw [hS]
      exact Finset.pred_card_le_card_erase
    omega
  obtain ⟨l, hl, m, hm, hlm⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  simp only [hS, Finset.mem_erase, Finset.mem_univ, and_true] at hl hm
  exact ⟨l, m, hl.2, hl.1, hm.2, hm.1, hlm⟩

end

section

theorem castSucc_ne_succ (k : Fin 5) : k.castSucc ≠ k.succ :=
  (Fin.castSucc_lt_succ : k.castSucc < k.succ).ne

theorem eq_of_rev_eq {n : ℕ} {a b : Fin n} (ha : Fin.rev a = a) (hb : Fin.rev b = b) :
    a = b := by
  apply Fin.ext
  have ha' : n - (a.val + 1) = a.val := by
    simpa [Fin.val_rev] using congrArg Fin.val ha
  have hb' : n - (b.val + 1) = b.val := by
    simpa [Fin.val_rev] using congrArg Fin.val hb
  omega

theorem exists_two_off {m : ℕ} (hm : 5 ≤ m) (i j c : Fin m) :
    ∃ l n : Fin m, l ≠ n ∧ l ≠ i ∧ l ≠ j ∧ l ≠ c ∧ n ≠ i ∧ n ≠ j ∧ n ≠ c := by
  have hcard : 1 < ({i, j, c} : Finset (Fin m))ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_three (a := i) (b := j) (c := c)
    omega
  obtain ⟨l, hl, n, hn, hln⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hl hn
  exact ⟨l, n, hln, hl.1, hl.2.1, hl.2.2, hn.1, hn.2.1, hn.2.2⟩

lemma fin2_add_eq_zero {a a' : Fin 2} (h : a + a' = 0) : a = a' := by
  revert h
  fin_cases a <;> fin_cases a' <;> decide

theorem fin4_injective {α : Type*} {f : Fin 4 → α} (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2)
    (h03 : f 0 ≠ f 3) (h12 : f 1 ≠ f 2) (h13 : f 1 ≠ f 3) (h23 : f 2 ≠ f 3) :
    Function.Injective f := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h03 | exact absurd hij.symm h03
    | exact absurd hij h12 | exact absurd hij.symm h12
    | exact absurd hij h13 | exact absurd hij.symm h13
    | exact absurd hij h23 | exact absurd hij.symm h23

lemma fin_last_ne_castSucc' {m : ℕ} (i : Fin m) :
    (Fin.last m : Fin (m + 1)) ≠ Fin.castSucc i := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_last, Fin.val_castSucc] at this
  omega

theorem fin_succ_last_last {r : ℕ} :
    (Fin.last r).succ = (Fin.last (r + 1) : Fin (r + 2)) := by
  ext
  rw [Fin.val_succ, Fin.val_last, Fin.val_last]

theorem ggSL9_exists_third {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

lemma ggTWPat2_path_embed {L n : ℕ} (hL : 2 ≤ L) (f : Fin L → Fin n)
    (hf : Function.Injective f)
    (hpath : ∀ i j : Fin L, i ≠ j →
      ((f i).val + 1 = (f j).val ∨ (f j).val + 1 = (f i).val ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val)) :
    (∃ c : ℕ, ∀ i : Fin L, (f i).val = c + i.val) ∨
      (∃ c' : ℕ, ∀ i : Fin L, (f i).val + i.val = c') := by
  have h0L : 0 < L := by omega
  have h1L : 1 < L := by omega
  have hdir : ∀ (k : ℕ) (hk : k + 1 < L),
      (f ⟨k, Nat.lt_of_succ_lt hk⟩).val + 1 = (f ⟨k + 1, hk⟩).val ∨
      (f ⟨k + 1, hk⟩).val + 1 = (f ⟨k, Nat.lt_of_succ_lt hk⟩).val := by
    intro k hk
    have hne : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin L) ≠ ⟨k + 1, hk⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    exact (hpath _ _ hne).mpr (Or.inl rfl)
  have hconst : ∀ (k : ℕ) (hk : k + 1 + 1 < L),
      (f ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩).val + 1 =
        (f ⟨k + 1, Nat.lt_of_succ_lt hk⟩).val →
      (f ⟨k + 1, Nat.lt_of_succ_lt hk⟩).val + 1 = (f ⟨k + 1 + 1, hk⟩).val := by
    intro k hk hup
    by_contra hnot
    have hdown := (hdir (k + 1) hk).resolve_left hnot
    have heq : f ⟨k + 1 + 1, hk⟩ = f ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩ := by
      apply Fin.ext
      omega
    have hne : (⟨k + 1 + 1, hk⟩ : Fin L) ≠ ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩ := by
      intro h; have := congrArg Fin.val h; simp only at this; omega
    exact hne (hf heq)
  have hup_all : (f ⟨0, h0L⟩).val + 1 = (f ⟨1, h1L⟩).val →
      ∀ (k : ℕ) (hk : k + 1 < L),
      (f ⟨k, Nat.lt_of_succ_lt hk⟩).val + 1 = (f ⟨k + 1, hk⟩).val := by
    intro h0 k
    induction k with
    | zero => intro hk; exact h0
    | succ k ih => intro hk; exact hconst k hk (ih (Nat.lt_of_succ_lt hk))
  have hup_P : (f ⟨0, h0L⟩).val + 1 = (f ⟨1, h1L⟩).val →
      ∀ i : Fin L, (f i).val = (f ⟨0, h0L⟩).val + i.val := by
    intro h0
    have hstep := hup_all h0
    intro i
    obtain ⟨k, hk⟩ := i
    induction k with
    | zero => rfl
    | succ k ih =>
        have hprev : (f ⟨k, Nat.lt_of_succ_lt hk⟩).val = (f ⟨0, h0L⟩).val + k :=
          ih (Nat.lt_of_succ_lt hk)
        have hs := hstep k hk
        rw [← hs, hprev]
        change (f ⟨0, h0L⟩).val + k + 1 = (f ⟨0, h0L⟩).val + (k + 1)
        omega
  have hconst_down : ∀ (k : ℕ) (hk : k + 1 + 1 < L),
      (f ⟨k + 1, Nat.lt_of_succ_lt hk⟩).val + 1 =
        (f ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩).val →
      (f ⟨k + 1 + 1, hk⟩).val + 1 = (f ⟨k + 1, Nat.lt_of_succ_lt hk⟩).val := by
    intro k hk hdown
    by_contra hnot
    have hup := (hdir (k + 1) hk).resolve_right hnot
    have heq : f ⟨k + 1 + 1, hk⟩ = f ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩ := by
      apply Fin.ext
      omega
    have hne : (⟨k + 1 + 1, hk⟩ : Fin L) ≠ ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩ := by
      intro h; have := congrArg Fin.val h; simp only at this; omega
    exact hne (hf heq)
  have hdown_all : (f ⟨1, h1L⟩).val + 1 = (f ⟨0, h0L⟩).val →
      ∀ (k : ℕ) (hk : k + 1 < L),
      (f ⟨k + 1, hk⟩).val + 1 = (f ⟨k, Nat.lt_of_succ_lt hk⟩).val := by
    intro h0 k
    induction k with
    | zero => intro hk; exact h0
    | succ k ih => intro hk; exact hconst_down k hk (ih (Nat.lt_of_succ_lt hk))
  have hdown_Q : (f ⟨1, h1L⟩).val + 1 = (f ⟨0, h0L⟩).val →
      ∀ i : Fin L, (f i).val + i.val = (f ⟨0, h0L⟩).val := by
    intro h0
    have hstep := hdown_all h0
    intro i
    obtain ⟨k, hk⟩ := i
    induction k with
    | zero => rfl
    | succ k ih =>
        have hprev : (f ⟨k, Nat.lt_of_succ_lt hk⟩).val + k = (f ⟨0, h0L⟩).val :=
          ih (Nat.lt_of_succ_lt hk)
        have hs := hstep k hk
        change (f ⟨k + 1, hk⟩).val + (k + 1) = (f ⟨0, h0L⟩).val
        omega
  by_cases h0 : (f ⟨0, h0L⟩).val + 1 = (f ⟨1, h1L⟩).val
  · left; exact ⟨(f ⟨0, h0L⟩).val, hup_P h0⟩
  · right
    have hd0 : (f ⟨1, h1L⟩).val + 1 = (f ⟨0, h0L⟩).val :=
      (hdir 0 h1L).resolve_left h0
    exact ⟨(f ⟨0, h0L⟩).val, hdown_Q hd0⟩

lemma hmbSL_castSucc_ne_succ {m : ℕ} (k : Fin m) : k.castSucc ≠ k.succ := by
  intro h
  exact absurd (congrArg Fin.val h) (by simp)

lemma l72_ne01 : (0 : Fin 7) ≠ 1 := by decide

theorem mem_pair_iff {m tail : ℕ} (k : Fin (m + 1))
    (a : Fin (2 * m + 1 + 1 + tail)) :
    (2 * k.val ≤ a.val ∧ a.val < 2 * k.val + 2) ↔ a.val / 2 = k.val := by
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · intro h
    have h' := (Nat.div_eq_iff (k := 2) (x := a.val) (y := k.val) (by norm_num)).mp h
    omega

theorem rev_ne_rev_of_ne {n : ℕ} {p q : Fin n} (h : p ≠ q) :
    Fin.rev p ≠ Fin.rev q := fun hh => h (Fin.rev_injective hh)

lemma zsna_one_ne_three : (1 : Fin 4) ≠ 3 := by decide +kernel

section

open Module
variable {n : ℕ}

theorem val_one_fin (h : 1 ≤ n) : ((1 : Fin (n + 1))).val = 1 := by
  rw [Fin.val_one' (n + 1)]
  exact Nat.mod_eq_of_lt (by omega)

end

section

variable {d : ℕ}

theorem castSucc_ne_castSucc' {i j : Fin d} (h : i ≠ j) : i.castSucc ≠ j.castSucc := fun e =>
  h (Fin.castSucc_injective _ e)

end

section

variable {m : ℕ}

theorem fin_one_ne_zero' : (1 : Fin (m + 2)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp at this

end

section

variable {Ω : Type*} {r : Fin 3 → Ω → Ω}

theorem rr_ne (hinv : ∀ i x, r i (r i x) = x) (hdist : ∀ x, Function.Injective fun i => r i x)
    {a b : Fin 3} (hab : a ≠ b) (x : Ω) : r b (r a x) ≠ x := by
  intro h
  apply hab
  apply hdist x
  change r a x = r b x
  rw [← hinv b (r a x), h]

end

end

end CFSG

end

namespace CFSG.HardMathSupport.Solomon.Coordinator.B3B
variable {n : ℕ}

public theorem _root_.CFSG.LieType.SeitzGeneration.HeisP.natAdd_ne_castAdd_fin (j i : Fin n) : Fin.natAdd n j ≠ Fin.castAdd n i :=
  (castAdd_ne_natAdd i j).symm

end CFSG.HardMathSupport.Solomon.Coordinator.B3B
