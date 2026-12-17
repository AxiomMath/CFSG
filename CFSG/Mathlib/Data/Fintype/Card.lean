module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.MinMax
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.MinMax
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.NormNum.Ineq

/-!
# Supplementary lemmas for `Mathlib.Data.Fintype.Card`

Lemmas about notions from `Mathlib.Data.Fintype.Card` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_filter_fin (m : ℕ) (f : ℕ → Bool) :
    (Finset.univ.filter fun i : Fin m => f i.1 = true).card = (List.range m).countP f := by
  have e : (Finset.univ.filter fun i : Fin m => f i.1 = true).map Fin.valEmbedding =
      (Finset.range m).filter fun i => f i = true := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.2, hi⟩
    · rintro ⟨hx, hf⟩
      exact ⟨⟨x, hx⟩, hf, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, e, Finset.card_filter]
  clear e
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.countP_append]
    cases h : f m <;> simp [h]

theorem card_filter_le_val (n k : ℕ) :
    (Finset.univ.filter fun c : Fin n => k ≤ (c : ℕ)).card = n - k := by
  have h : (Finset.univ.filter fun c : Fin n => k ≤ (c : ℕ)).map Fin.valEmbedding =
      Finset.Ico k n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨hc, c.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h, Nat.card_Ico]

theorem card_filter_ne_ne : ∀ a b : Fin 7, a ≠ b →
    (Finset.univ.filter fun x : Fin 7 => x ≠ a ∧ x ≠ b).card = 5 := by
  decide

theorem card_fin_eq (N : Nat) (p : Nat → Prop) [DecidablePred p] :
    (Finset.univ.filter fun w : Fin N => p w.val).card = ((Finset.range N).filter p).card := by
  rw [Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun k => if p k then 1 else 0)]

theorem card_lt (m k : ℕ) (hk : k ≤ m) : Fintype.card {i : Fin m // i.val < k} = k := by
  rw [Fintype.card_subtype]
  have := Fin.card_filter_val_lt (n := m) (m := k)
  rw [this]
  omega

theorem card_sdiff_pair : ∀ a b : Fin 8, a ≠ b → (Finset.univ \ {a, b} : Finset (Fin 8)).card = 6 := by
  decide

theorem forall_eq_five {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (h5 : Fintype.card Ω = 5)
    {a b c d e : Ω} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c)
    (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ∀ t : Ω, t = a ∨ t = b ∨ t = c ∨ t = d ∨ t = e := by
  classical
  have hcard : ({a, b, c, d, e} : Finset Ω).card = Fintype.card Ω := by
    rw [h5, Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
  have hU := Finset.eq_univ_of_card _ hcard
  intro t
  have ht : t ∈ ({a, b, c, d, e} : Finset Ω) := by
    rw [hU]
    exact Finset.mem_univ t
  simpa using ht

section

variable {m : ℕ} (F : Finset (Fin m))

theorem card_notMem_finset : Fintype.card {i : Fin m // i ∉ F} = m - F.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

end

section

variable {n : ℕ}

theorem card_compl_pair {i j : Fin n} (hij : i ≠ j) :
    (({i, j}ᶜ : Finset (Fin n))).card = n - 2 := by
  rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]

end

section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem exists_avoiding (h5 : Fintype.card Ω = 5) (x y z t : Ω) :
    ∃ ω : Ω, ω ≠ x ∧ ω ≠ y ∧ ω ≠ z ∧ ω ≠ t := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset Ω) ⊆ {x, y, z, t} := by
    intro ω _
    by_cases h1 : ω = x
    · simp [h1]
    by_cases h2 : ω = y
    · simp [h2]
    by_cases h3 : ω = z
    · simp [h3]
    simp [hcon ω h1 h2 h3]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, h5] at h1
  have h2 : ({x, y, z, t} : Finset Ω).card ≤ 4 := Finset.card_le_four
  omega

end

section

universe u v

open scoped symmDiff in
theorem bil_card_compl_symmDiff_single :
    ∀ (s : Finset (Fin 4)) (p : Fin 4), ((s ∆ {p})ᶜ).card % 2 = (s.card + 1) % 2 := by
  decide

theorem card_compl_four {I : Finset (Fin 8)} (hI : I.card = 4) : Iᶜ.card = 4 := by
  rw [Finset.card_compl, Fintype.card_fin, hI]

theorem card_complement_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Fintype.card {t : Fin n // t ≠ i ∧ t ≠ j} = n - 2 := by
  classical
  have hp : Fintype.card {t : Fin n // t = i ∨ t = j} = 2 := by
    rw [Fintype.card_subtype]
    have heq : Finset.univ.filter (fun t : Fin n => t = i ∨ t = j) = {i, j} := by
      ext t; simp
    rw [heq, Finset.card_pair hij]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun t : Fin n =>
    (not_or : ¬ (t = i ∨ t = j) ↔ t ≠ i ∧ t ≠ j).symm)),
    Fintype.card_subtype_compl, Fintype.card_fin, hp]

open scoped IsMulCommutative in
theorem card_eq_mul_card_of_fiber_card_sec9
    {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (n : ℕ)
    (hfiber : ∀ b : β, Fintype.card {a : α // f a = b} = n) :
    Fintype.card α = n * Fintype.card β := by
  classical
  let e : α ≃ Σ b : β, {a : α // f a = b} :=
    { toFun := fun a => ⟨f a, ⟨a, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := by
        intro a
        rfl
      right_inv := by
        intro p
        rcases p with ⟨b, a, ha⟩
        dsimp at ha ⊢
        subst ha
        rfl }
  calc
    Fintype.card α = Fintype.card (Σ b : β, {a : α // f a = b}) :=
      Fintype.card_congr e
    _ = ∑ b : β, Fintype.card {a : α // f a = b} := Fintype.card_sigma
    _ = ∑ _b : β, n := by simp [hfiber]
    _ = n * Fintype.card β := by simp [Nat.mul_comm]

theorem card_erase_five (p : Fin 5) : (Finset.univ.erase p).card = 4 := by
  simp

theorem exists_ne_of_card_lt {E : Type*} [Fintype E] [DecidableEq E] (s : Finset E)
    (h : s.card < Fintype.card E) : ∃ x : E, x ∉ s := by
  by_contra hcon
  push Not at hcon
  have : s = Finset.univ := Finset.eq_univ_of_forall hcon
  rw [this, Finset.card_univ] at h
  exact lt_irrefl _ h

theorem exists_ne_of_card_three {β : Type*} [Fintype β] [DecidableEq β]
    (hβ : 3 ≤ Fintype.card β) (a b : β) : ∃ c, c ≠ a ∧ c ≠ b := by
  have hcard : ({a, b} : Finset β).card < (Finset.univ : Finset β).card := by
    rw [Finset.card_univ]
    calc ({a, b} : Finset β).card ≤ 2 := Finset.card_le_two
      _ < 3 := by norm_num
      _ ≤ Fintype.card β := hβ
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨c, by simpa using hc⟩

theorem exists_two_ne_of_card_ge_three
    {I : Type*} [Fintype I] [DecidableEq I]
    (i0 : I) (hI3 : 3 ≤ Fintype.card I) :
    ∃ i1 i2 : I, i1 ≠ i0 ∧ i2 ≠ i0 ∧ i2 ≠ i1 := by
  classical
  let rows : Finset I := Finset.univ.erase i0
  have hrows_card : rows.card = Fintype.card I - 1 := by
    dsimp [rows]
    rw [Finset.card_erase_of_mem (by simp : i0 ∈ (Finset.univ : Finset I))]
    simp
  have hrows_two : 2 ≤ rows.card := by
    rw [hrows_card]
    omega
  have hrows_pos : 0 < rows.card := by omega
  rcases Finset.card_pos.mp hrows_pos with ⟨i1, hi1rows⟩
  let rows' : Finset I := rows.erase i1
  have hrows'_card : rows'.card = rows.card - 1 := by
    dsimp [rows']
    exact Finset.card_erase_of_mem hi1rows
  have hrows'_pos : 0 < rows'.card := by
    rw [hrows'_card]
    omega
  rcases Finset.card_pos.mp hrows'_pos with ⟨i2, hi2rows'⟩
  have hi1_ne : i1 ≠ i0 := (Finset.mem_erase.mp hi1rows).1
  have hi2_ne_i1 : i2 ≠ i1 := (Finset.mem_erase.mp hi2rows').1
  have hi2rows : i2 ∈ rows := (Finset.mem_erase.mp hi2rows').2
  have hi2_ne_i0 : i2 ≠ i0 := (Finset.mem_erase.mp hi2rows).1
  exact ⟨i1, i2, hi1_ne, hi2_ne_i0, hi2_ne_i1⟩

theorem fd_exists_reps {ι : Type*} [Fintype ι] (σ : ι → ι) (h3 : ∀ x, σ (σ (σ x)) = x)
    (h1 : ∀ x, σ x ≠ x) :
    ∃ R : Finset ι, 3 * R.card = Fintype.card ι ∧
      (∀ x, ∃ r ∈ R, x = r ∨ x = σ r ∨ x = σ (σ r)) ∧
      ∀ r ∈ R, ∀ r' ∈ R, r' ≠ σ r ∧ r' ≠ σ (σ r) := by
  classical
  obtain ⟨rep, hrep, hrepσ⟩ : ∃ rep : ι → ι, (∀ x, rep x = x ∨ rep x = σ x ∨ rep x = σ (σ x)) ∧
      ∀ x, rep (σ x) = rep x := by
    set e := Fintype.equivFin ι
    refine ⟨fun x => e.symm (min (e x) (min (e (σ x)) (e (σ (σ x))))), fun x => ?_, fun x => ?_⟩
    · dsimp only
      rcases min_choice (e x) (min (e (σ x)) (e (σ (σ x)))) with h | h <;> rw [h]
      · exact Or.inl (e.symm_apply_apply x)
      · rcases min_choice (e (σ x)) (e (σ (σ x))) with h' | h' <;> rw [h']
        · exact Or.inr (Or.inl (e.symm_apply_apply _))
        · exact Or.inr (Or.inr (e.symm_apply_apply _))
    · dsimp only
      rw [h3, min_comm (e (σ (σ x))) (e x), min_left_comm]
  have hrr : ∀ x, rep (rep x) = rep x := by
    intro x
    rcases hrep x with h | h | h <;> rw [h]
    · exact h
    · rw [hrepσ, h]
    · rw [hrepσ, hrepσ, h]
  have hσσ : ∀ x, σ (σ x) ≠ x := fun x h => h1 x (by
    have h' := congrArg σ h
    rwa [h3, eq_comm] at h')
  have hfib : ∀ r, rep r = r → Finset.univ.filter (fun x => rep x = r) = {r, σ r, σ (σ r)} := by
    intro r hr
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      rcases hrep x with h | h | h
      · exact Or.inl (h.symm.trans hx)
      · refine Or.inr (Or.inr ?_)
        rw [← hx, h, h3]
      · refine Or.inr (Or.inl ?_)
        rw [← hx, h, h3]
    · rintro (rfl | rfl | rfl)
      · exact hr
      · rw [hrepσ, hr]
      · rw [hrepσ, hrepσ, hr]
  refine ⟨Finset.univ.filter (fun x => rep x = x), ?_, fun x => ?_, fun r hr r' hr' => ?_⟩
  · have hcard : Fintype.card ι = ∑ r ∈ Finset.univ.filter (fun x => rep x = x),
        (Finset.univ.filter (fun x => rep x = r)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun x _ => by simp [hrr])
    have h3c : ∀ r ∈ Finset.univ.filter (fun x => rep x = x),
        (Finset.univ.filter (fun x => rep x = r)).card = 3 := by
      intro r hr
      rw [hfib r (Finset.mem_filter.1 hr).2, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using (h1 (σ r)).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(h1 r).symm, (hσσ r).symm⟩
    rw [hcard, Finset.sum_congr rfl h3c, Finset.sum_const, smul_eq_mul, mul_comm]
  · refine ⟨rep x, by simp [hrr], ?_⟩
    rcases hrep x with h | h | h
    · exact Or.inl h.symm
    · refine Or.inr (Or.inr ?_)
      rw [h, h3]
    · refine Or.inr (Or.inl ?_)
      rw [h, h3]
  · have hr0 : rep r = r := (Finset.mem_filter.1 hr).2
    have hr0' : rep r' = r' := (Finset.mem_filter.1 hr').2
    refine ⟨fun h => h1 r ?_, fun h => hσσ r ?_⟩
    · rw [← h, ← hr0', h, hrepσ, hr0]
    · rw [← h, ← hr0', h, hrepσ, hrepσ, hr0]

theorem finset_fin_eq_filter_val_lt {r k : ℕ} (S : Finset (Fin r))
    (hdown : ∀ i ∈ S, ∀ j : Fin r, j ≤ i → j ∈ S) (hcard : S.card = r - k) :
    S = Finset.univ.filter (fun i : Fin r => i.val < r - k) := by
  ext i
  constructor
  · intro hi
    by_contra hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hlt
    have hsub : Finset.Iic i ⊆ S := fun j hj => hdown i hi j (Finset.mem_Iic.mp hj)
    have hle := Finset.card_le_card hsub
    rw [hcard, Fin.card_Iic] at hle
    omega
  · intro hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hni
    have hsub : S ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra hji
      have hij : i ≤ j := Nat.le_of_not_lt hji
      exact hni (hdown j hj i hij)
    have hle := Finset.card_le_card hsub
    rw [hcard, Fin.card_Iio] at hle
    omega

theorem frameSN_fintypeCard_ne {m : ℕ} (ω : Fin m) :
    Fintype.card {x : Fin m // x ≠ ω} = m - 1 := by
  have h1 : Fintype.card {x : Fin m // x ≠ ω} =
      Fintype.card (Fin m) - Fintype.card {x : Fin m // x = ω} :=
    Fintype.card_subtype_compl (fun x : Fin m => x = ω)
  rw [Fintype.card_subtype_eq ω, Fintype.card_fin] at h1
  exact h1

theorem ggK1Ak_card_fiber {ι γ : Type} [Fintype ι] [DecidableEq γ] (f : ι → γ) (c : γ) :
    Fintype.card {i : ι // f i = c} =
      Multiset.count c (Multiset.map f (Finset.univ : Finset ι).val) := by
  classical
  rw [Fintype.card_subtype, Finset.card_def, Multiset.count_map, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun a _ => eq_comm

lemma hdRo7A3ReflFixAux_mem_notMem {α : Type*} [Fintype α] {S : Finset α}
    (h : S.card < Fintype.card α) : ∃ x, x ∉ S := by
  by_contra hc
  push Not at hc
  have hcard : S.card = Fintype.card α := by
    rw [Finset.eq_univ_of_forall hc, Finset.card_univ]
  omega

theorem q2cFM_card_fin_lt {n m : ℕ} (h : m ≤ n) :
    (Finset.univ.filter (fun a : Fin n => a.val < m)).card = m := by
  rw [show (Finset.univ.filter (fun a : Fin n => a.val < m)) =
      (Finset.univ.filter (fun a : Fin n => a < m)) from by
    apply Finset.filter_congr; intro a _; rfl]
  rw [Fin.card_filter_val_lt, Nat.min_eq_right h]

section

variable {Δ : Type*} [Fintype Δ] [DecidableEq Δ]

theorem exists_three_ne_of_four_le_card (h4 : 4 ≤ Fintype.card Δ) (c : Δ) :
    ∃ x y z : Δ, x ≠ c ∧ y ≠ c ∧ z ≠ c ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({c} : Finset Δ))
    (t := Finset.univ) (by rw [Finset.card_univ, Finset.card_singleton]; omega)
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({c, x} : Finset Δ))
    (t := Finset.univ) (by rw [Finset.card_univ]; exact Finset.card_le_two.trans_lt (by omega))
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({c, x, y} : Finset Δ))
    (t := Finset.univ) (by rw [Finset.card_univ]; exact Finset.card_le_three.trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy hz
  exact ⟨x, y, z, hx, hy.1, hz.1, Ne.symm hy.2, Ne.symm hz.2.1, Ne.symm hz.2.2⟩

end

end

end CFSG

end

namespace CertificateChecks.KernelBM.FiveA

public theorem card_ge (m k : ℕ) (hk : k ≤ m) : Fintype.card {i : Fin m // k ≤ i.val} = m - k := by
  have e : Fintype.card {i : Fin m // k ≤ i.val} = Fintype.card {i : Fin m // ¬ i.val < k} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => not_lt.symm)
  rw [e, Fintype.card_subtype_compl, CFSG.card_lt m k hk, Fintype.card_fin]

end CertificateChecks.KernelBM.FiveA

namespace CFSG

public lemma card_eight_le {α : Type*} [DecidableEq α]
    (a b c d e f g h : α) :
    ({a, b, c, d, e, f, g, h} : Finset α).card ≤ 8 := by
  have h1 : ({a, b, c, d, e, f, g, h} : Finset α) = [a, b, c, d, e, f, g, h].toFinset := by simp
  rw [h1]
  simpa using List.toFinset_card_le [a, b, c, d, e, f, g, h]

end CFSG
