module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Init.Classical
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Pairwise
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.PropLemmas
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Perm.Support`

Lemmas about notions from `Mathlib.GroupTheory.Perm.Support` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Equiv in
open Equiv.Perm in
theorem involution_support_even {m : ℕ} {σ : Perm (Fin m)} (h : σ * σ = 1) :
    ∃ k : ℕ, σ.supportFinset.card = 2 * k := by
  have hpow : σ ^ 2 = 1 := by rw [pow_two, h]
  have hrep := Equiv.Perm.cycleType_of_pow_prime_eq_one hpow
  have hsum := Equiv.Perm.sum_cycleType σ
  rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
  exact ⟨σ.cycleType.card, by rw [← hsum]; ring⟩

theorem isSwap_conj {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ.IsSwap) (τ : Equiv.Perm (Fin n)) :
    (τ * σ * τ⁻¹).IsSwap := by
  obtain ⟨x, y, hxy, rfl⟩ := hσ
  refine ⟨τ x, τ y, τ.injective.ne hxy, ?_⟩
  exact (Equiv.swap_apply_apply τ x y).symm

theorem isSwap_of_mul_self_eq_one_fin_three (σ : Equiv.Perm (Fin 3)) (h1 : σ ≠ 1)
    (h2 : σ * σ = 1) : σ.IsSwap := by
  have key : ∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 → σ * σ = 1 → σ.supportFinset.card = 2 := by
    decide
  exact Equiv.Perm.card_supportFinset_eq_two.1 (key σ h1 h2)

theorem isSwap_of_sq_eq_one :
    ∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 → σ ^ 2 = 1 → σ.IsSwap := by
  have h : ∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 → σ ^ 2 = 1 →
      ∃ x y : Fin 3, x ≠ y ∧ σ = Equiv.swap x y := by
    decide
  exact h

open Equiv in
theorem mem_support_iff_of_comm {n : ℕ} {σ π : Perm (Fin n)} (h : π * σ = σ * π)
    (v : Fin n) : π v ∈ σ.supportFinset ↔ v ∈ σ.supportFinset := by
  rw [Perm.mem_supportFinset_iff, Perm.mem_supportFinset_iff]
  have h1 : σ (π v) = π (σ v) := by rw [← Perm.mul_apply, ← h, Perm.mul_apply]
  rw [h1]
  exact π.injective.ne_iff

section

open Matrix
variable {n : ℕ}

theorem eq_of_isSwap_of_support_eq {σ τ : Equiv.Perm (Fin n)} (hσ : σ.IsSwap) (hτ : τ.IsSwap)
    (h : σ.supportFinset = τ.supportFinset) : σ = τ := by
  obtain ⟨a, b, hab, rfl⟩ := hσ
  obtain ⟨c, d, hcd, rfl⟩ := hτ
  rw [Equiv.Perm.supportFinset_swap hab, Equiv.Perm.supportFinset_swap hcd] at h
  have h' := congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) h
  simp only [Finset.coe_pair] at h'
  rcases Set.pair_eq_pair_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Equiv.swap_comm _ _

end

section

universe u

open Equiv in
theorem certificate3 :
      ∀ t s : Equiv.Perm (Fin 4), t.supportFinset.card = 2 → s.supportFinset.card = 2 →
        ∃ g : Equiv.Perm (Fin 4), g * t * g⁻¹ = s := by
  intro t s ht hs
  revert t s ht hs
  decide

set_option maxRecDepth 10000 in
lemma certificate4 :
    ∀ t s : Equiv.Perm (Fin 4), t.supportFinset.card = 4 → t ^ 2 ≠ 1 →
      s.supportFinset.card = 4 → s ^ 2 ≠ 1 →
        ∃ g : Equiv.Perm (Fin 4), g * t * g⁻¹ = s := by
  intro t s ht ht2 hs hs2
  revert t s ht ht2 hs hs2
  decide

set_option maxRecDepth 10000 in
lemma certificate5 :
    ∀ t : Equiv.Perm (Fin 4), t.supportFinset.card = 4 → t ^ 2 ≠ 1 →
      ∃ u v : Equiv.Perm (Fin 4),
        u.supportFinset.card = 4 ∧ u ^ 2 ≠ 1 ∧
        v.supportFinset.card = 4 ∧ v ^ 2 ≠ 1 ∧
          (t * u * v).supportFinset.card = 2 := by
  intro t ht ht2
  revert t ht ht2
  decide

open Equiv Equiv.Perm in
theorem eq_of_commute_two {σ c c' : Perm (Fin 10)} {a : Fin 10}
    (h : σ * c = c * σ) (h' : σ * c' = c' * σ) (ha : a ∈ c.supportFinset) (ha' : a ∈ c'.supportFinset)
    (hint : c.supportFinset ∩ c'.supportFinset = {a}) : σ a = a := by
  have h1 : σ a ∈ c.supportFinset := (Equiv.Perm.mem_supportFinset_iff_of_commute h a).2 ha
  have h2 : σ a ∈ c'.supportFinset := (Equiv.Perm.mem_supportFinset_iff_of_commute h' a).2 ha'
  have hm : σ a ∈ c.supportFinset ∩ c'.supportFinset := Finset.mem_inter.2 ⟨h1, h2⟩
  rw [hint] at hm
  simpa using hm

lemma eq_swap_of_apply_ne {m : ℕ} {x : Equiv.Perm (Fin m)} (hx : x.IsSwap)
    {u : Fin m} (hu : x u ≠ u) : x = Equiv.swap u (x u) := by
  obtain ⟨p, q, hpq, rfl⟩ := hx
  have hupq : u = p ∨ u = q := (Equiv.swap_apply_ne_self_iff.mp hu).2
  rcases hupq with h | h
  · subst h
    simp
  · subst h
    rw [Equiv.swap_comm]
    simp

open Equiv in
lemma four_card :
    (swap 0 1 * swap 2 3 * swap 4 5 * swap 6 7 : Perm (Fin 8)).supportFinset.card = 8 := by decide

lemma ggMUP1_swap_disjoint {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hcomm : Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b)
    (hne : Equiv.swap a b ≠ Equiv.swap c d) :
    Equiv.Perm.Disjoint (Equiv.swap a b) (Equiv.swap c d) := by
  rw [Equiv.Perm.disjoint_iff_eq_or_eq]
  intro x
  by_contra h
  push Not at h
  obtain ⟨hx1, hx2⟩ := h
  have hxt : x ∈ (Equiv.swap c d).supportFinset := by
    rw [Equiv.Perm.mem_supportFinset_iff]; exact hx2
  have hxs : x ∈ (Equiv.swap a b).supportFinset := by
    rw [Equiv.Perm.mem_supportFinset_iff]; exact hx1
  have hfx_t : Equiv.swap a b x ∈ (Equiv.swap c d).supportFinset :=
    (Equiv.Perm.mem_supportFinset_iff_of_commute hcomm x).mpr hxt
  have hb_or : x = a ∨ x = b := by
    have := hxs
    rwa [Equiv.Perm.supportFinset_swap hab, Finset.mem_insert, Finset.mem_singleton] at this
  have hsx : Equiv.swap a b x = a ∨ Equiv.swap a b x = b := by
    rcases hb_or with hx | hx
    · exact Or.inr (by rw [hx, Equiv.swap_apply_left])
    · exact Or.inl (by rw [hx, Equiv.swap_apply_right])
  have ha_t : a ∈ (Equiv.swap c d).supportFinset := by
    rcases hb_or with hx | hx
    · exact hx ▸ hxt
    · rcases hsx with h | h
      · rw [← h]; exact hfx_t
      · exact absurd (h.trans hx.symm) hx1
  have hb_t : b ∈ (Equiv.swap c d).supportFinset := by
    rcases hb_or with hx | hx
    · rcases hsx with h | h
      · exact absurd (h.trans hx.symm) hx1
      · rw [← h]; exact hfx_t
    · exact hx ▸ hxt
  have ha_cd : a = c ∨ a = d := by
    have := ha_t
    rwa [Equiv.Perm.supportFinset_swap hcd, Finset.mem_insert, Finset.mem_singleton] at this
  have hb_cd : b = c ∨ b = d := by
    have := hb_t
    rwa [Equiv.Perm.supportFinset_swap hcd, Finset.mem_insert, Finset.mem_singleton] at this
  rcases ha_cd with hac | had
  · rcases hb_cd with hbc | hbd
    · exact hab (by rw [hac, hbc])
    · exact hne (by rw [hac, hbd])
  · rcases hb_cd with hbc | hbd
    · exact hne (by rw [had, hbc, Equiv.swap_comm])
    · exact hab (by rw [had, hbd])

theorem isSwap_mul_self {m : ℕ} {σ : Equiv.Perm (Fin m)} (h : σ.IsSwap) :
    σ * σ = 1 := by
  rcases h with ⟨x, y, hxy, rfl⟩
  exact Equiv.swap_mul_self x y

theorem isSwap_permCongr_iff {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (σ : Equiv.Perm α) : (e.permCongr σ).IsSwap ↔ σ.IsSwap := by
  constructor
  · rintro ⟨x, y, hxy, h⟩
    refine ⟨e.symm x, e.symm y, fun h' => hxy (e.symm.injective h'), ?_⟩
    have : σ = e.symm.permCongr (e.permCongr σ) := by
      ext a
      simp [Equiv.permCongr_apply]
    rw [this, h, Equiv.permCongr_def, Equiv.symm_trans_swap_trans]
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨e x, e y, fun h' => hxy (e.injective h'), by
      rw [Equiv.permCongr_def, Equiv.symm_trans_swap_trans]⟩

theorem permCongr_support_card
    {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (e : A ≃ B) (p : Equiv.Perm A) :
    (e.permCongr p).supportFinset.card =
      p.supportFinset.card := by
  have hsupport :
      (e.permCongr p).supportFinset =
        p.supportFinset.map e.toEmbedding := by
    ext y
    simp only [Equiv.Perm.mem_supportFinset_iff,
      Equiv.permCongr_apply, Finset.mem_map]
    constructor
    · intro hy
      refine
        ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      intro hfix
      exact hy
        ((congrArg e hfix).trans
          (e.apply_symm_apply y))
    · rintro ⟨x, hx, hxy⟩
      intro hfix
      apply hx
      apply e.injective
      calc
        e (p x) = e.permCongr p (e x) := by
          simp only [Equiv.permCongr_apply,
            e.symm_apply_apply]
        _ = e.permCongr p y :=
          congrArg (e.permCongr p) hxy
        _ = y := hfix
        _ = e x := hxy.symm
  rw [hsupport, Finset.card_map]

open Equiv in
theorem sign_swap_ne_one {t : Perm (Fin 5)} (ht : t.IsSwap) : t ≠ 1 := by
  obtain ⟨x, y, hxy, rfl⟩ := ht
  intro h
  have := congrArg (fun f : Perm (Fin 5) => f x) h
  simp at this
  exact hxy this.symm

open Equiv Equiv.Perm in
theorem swap_disjoint {α : Type*} [DecidableEq α] {a b d e : α}
    (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) :
    (swap a b).Disjoint (swap d e) := by
  intro x
  by_cases hx : x = a ∨ x = b
  · right
    apply swap_apply_of_ne_of_ne
    · rcases hx with rfl | rfl <;> assumption
    · rcases hx with rfl | rfl <;> assumption
  · left
    push Not at hx
    exact swap_apply_of_ne_of_ne hx.1 hx.2

open Equiv Equiv.Perm in
theorem swap_swap_disjoint {n : ℕ} {a b c d : Fin n} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : (swap a b).Disjoint (swap c d) := by
  intro x
  by_cases hx : x = a ∨ x = b
  · right
    apply swap_apply_of_ne_of_ne
    · rcases hx with rfl | rfl <;> assumption
    · rcases hx with rfl | rfl <;> assumption
  · left
    push Not at hx
    exact swap_apply_of_ne_of_ne hx.1 hx.2

open Equiv in
lemma two_two_card : (swap 0 1 * swap 2 3 : Perm (Fin 8)).supportFinset.card = 4 := by decide

section

open Equiv Equiv.Perm Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem support_swap_mul_swap_of_ne {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (swap a b * swap b c).supportFinset = {a, b, c} :=
  supportFinset_swap_mul_swap (by simp [hab, hac, hbc])

end

section

open scoped Pointwise
open Equiv Equiv.Perm
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma cyc3_mem_support_left {a b c : Fin n} (_hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : a ∈ (swap a b * swap a c).supportFinset := by
  rw [Equiv.Perm.mem_supportFinset_iff, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)]
  exact Ne.symm hac

omit [NeZero n] in
lemma support_cyc3_subset {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) :
    (swap a b * swap a c).supportFinset ⊆ ({a, b, c} : Finset (Fin n)) := by
  refine (Equiv.Perm.supportFinset_mul_subset _ _).trans ?_
  rw [Equiv.Perm.supportFinset_swap hab, Equiv.Perm.supportFinset_swap hac]
  intro x hx
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  tauto

end

end

end CFSG
