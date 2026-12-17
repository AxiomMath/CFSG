module

public import Mathlib.Data.Fintype.Perm
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Supplementary lemmas for `Mathlib.Logic.Equiv.Defs`

Lemmas about notions from `Mathlib.Logic.Equiv.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Equiv in
theorem exists_perm_eq_zero_one {p q : Fin 8} (hpq : p ≠ q) :
    ∃ g : Perm (Fin 8), g p = 0 ∧ g q = 1 := by
  set r := swap 0 p q with hr
  have hr0 : r ≠ 0 := by
    intro h
    apply hpq
    have : swap 0 p q = swap 0 p p := by rw [← hr, h, swap_apply_right]
    exact ((swap 0 p).injective this).symm
  refine ⟨swap 1 r * swap 0 p, ?_, ?_⟩
  · rw [Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne (by decide) (Ne.symm hr0)]
  · rw [Perm.mul_apply, ← hr, swap_apply_right]

theorem exists_perm_of_ne : ∀ i j : Fin 3, i ≠ j → ∃ p : Equiv.Perm (Fin 3), p 0 = i ∧ p 1 = j := by
  decide

section

lemma hdRo7DSmGenAux_exists_perm_pair {n : ℕ} (a b x y : Fin n)
    (hab : a ≠ b) (hxy : x ≠ y) : ∃ σ : Equiv.Perm (Fin n), σ a = x ∧ σ b = y := by
  by_cases hxa : x = a
  · have hay : a ≠ y := fun h => hxy (by rw [hxa, h])
    refine ⟨Equiv.swap b y, ?_, ?_⟩
    · rw [hxa, Equiv.swap_apply_of_ne_of_ne hab hay]
    · exact Equiv.swap_apply_left b y
  · refine ⟨Equiv.swap (Equiv.swap a x b) y * Equiv.swap a x, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      refine Equiv.swap_apply_of_ne_of_ne ?_ hxy
      by_cases hxb : x = b
      · rw [hxb, Equiv.swap_apply_right]; exact Ne.symm hab
      · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm hxb)]; exact hxb
    · rw [Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_left _ _

theorem label_perm_unique {α : Type*} {k : ℕ} (blk : α → Option (Fin k))
    (hsurj : ∀ j : Fin k, ∃ p, blk p = some j) {x : Equiv.Perm α}
    {π π' : Equiv.Perm (Fin k)}
    (h : ∀ p, blk (x p) = (blk p).map π) (h' : ∀ p, blk (x p) = (blk p).map π') :
    π = π' := by
  apply Equiv.Perm.ext
  intro j
  obtain ⟨p, hp⟩ := hsurj j
  have key : (blk p).map π = (blk p).map π' := by rw [← h p, ← h' p]
  rw [hp] at key
  exact Option.some.inj key

theorem mp_perm_values (p : Equiv.Perm (Fin 3)) :
    (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 2) ∨ (p 0 = 1 ∧ p 1 = 0 ∧ p 2 = 2) ∨
    (p 0 = 0 ∧ p 1 = 2 ∧ p 2 = 1) ∨ (p 0 = 1 ∧ p 1 = 2 ∧ p 2 = 0) ∨
    (p 0 = 2 ∧ p 1 = 0 ∧ p 2 = 1) ∨ (p 0 = 2 ∧ p 1 = 1 ∧ p 2 = 0) := by
  have h01 : p 0 ≠ p 1 := fun h => absurd (p.injective h) (by decide)
  have h02 : p 0 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
  have h12 : p 1 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
  generalize p 0 = a at h01 h02 ⊢
  generalize p 1 = b at h01 h12 ⊢
  generalize p 2 = c at h02 h12 ⊢
  revert a b c
  decide

theorem om8_symm_zero (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : σ.symm 0 = 0 := by
  have h := congrArg σ.symm hσ
  simpa using h.symm

theorem perm_last_eq_last {m : ℕ} {σ' : Equiv.Perm (Fin m)}
    {σ : Equiv.Perm (Fin (m + 1))} (hσ : ∀ i, σ (Fin.castSucc i) = Fin.castSucc (σ' i)) :
    σ (Fin.last m) = Fin.last m := by
  obtain ⟨x, hx⟩ := σ.surjective (Fin.last m)
  rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
  · rw [hσ i] at hx
    exact absurd hx (Fin.castSucc_ne_last (σ' i))
  · exact hx

theorem perm_tail {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))} (hσ : σ 0 = 0) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, σ i.succ = (π i).succ := by
  refine ⟨(Equiv.Perm.decomposeFin σ).2, fun i => ?_⟩
  have hσ' : σ = Equiv.Perm.decomposeFin.symm (Equiv.Perm.decomposeFin σ) :=
    (Equiv.symm_apply_apply Equiv.Perm.decomposeFin σ).symm
  have hz : (Equiv.Perm.decomposeFin σ).1 = 0 := by
    have h := Equiv.Perm.decomposeFin_symm_apply_zero (n := n)
      (p := (Equiv.Perm.decomposeFin σ).1) (e := (Equiv.Perm.decomposeFin σ).2)
    rw [← hσ'] at h
    exact h.symm.trans hσ
  rw [hσ', Equiv.Perm.decomposeFin_symm_apply_succ, hz]
  simp

lemma qTwoChartHub_exists_perm_pair {n : ℕ} {p q i j : Fin (n + 1)}
    (hpq : p ≠ q) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), σ p = i ∧ σ q = j := by
  have hf : Function.Injective ![p, q] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hg : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ![p, q] ![i, j] hf hg
  exact ⟨σ, by simpa using hσ 0, by simpa using hσ 1⟩

theorem qd6g_pair_perm (a b : Fin 6) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 6), σ 4 = a ∧ σ 5 = b := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin 2 => if i = 0 then (4 : Fin 6) else 5)
    (fun i : Fin 2 => if i = 0 then a else b)
    (by decide) (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
  exact ⟨σ, hσ 0, hσ 1⟩

theorem spFour_exists_order {s : ℕ} {i0 j : Fin (s + 3)} (hij : j ≠ i0) :
    ∃ β : Fin (s + 3) ≃ Fin (s + 3), β 0 = j ∧ β (Fin.last (s + 2)) = i0 := by
  set τ₁ : Equiv.Perm (Fin (s + 3)) := Equiv.swap 0 j with hτ₁
  have h0l : (0 : Fin (s + 3)) ≠ Fin.last (s + 2) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    omega
  have hi0' : τ₁ i0 ≠ 0 := by
    intro h
    apply hij
    have h' := congrArg τ₁ h
    rw [hτ₁, Equiv.swap_apply_self, Equiv.swap_apply_left] at h'
    exact h'.symm
  refine ⟨(Equiv.swap (Fin.last (s + 2)) (τ₁ i0)).trans τ₁, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h0l hi0'.symm, hτ₁,
      Equiv.swap_apply_left]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, hτ₁, Equiv.swap_apply_self]

section

open scoped Pointwise
open Equiv
variable {X : Type*} {Y : Type*} {f : X → Y}

theorem fibre_perm_unique (hf : Function.Surjective f) {π : Perm X} {σ τ : Perm Y}
    (hσ : ∀ x, f (π x) = σ (f x)) (hτ : ∀ x, f (π x) = τ (f x)) : σ = τ :=
  Equiv.ext fun y => by
    obtain ⟨x, rfl⟩ := hf y
    rw [← hσ, hτ]

end

end

end CFSG
