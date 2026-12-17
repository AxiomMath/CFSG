module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Init.Core
public import Mathlib.GroupTheory.Perm.Support.Basic
public import Mathlib.GroupTheory.Perm.Support.Disjoint
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.Perm.Support.NoncommProd

/-!
# Supplementary lemmas for `Mathlib.Data.Fintype.Defs`

Lemmas about notions from `Mathlib.Data.Fintype.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_orbit_reps {α : Type*} [Finite α] (f : α → α)
    (hf : Function.Injective f) :
    ∃ R : Finset α, ∀ a, ∃! a₀, a₀ ∈ R ∧ ∃ k : ℕ, f^[k] a₀ = a := by
  classical
  have hpos : ∀ a, 0 < Function.minimalPeriod f a := fun a =>
    Function.minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts a)
  let s : Setoid α :=
    { r := fun a b => ∃ k : ℕ, f^[k] a = b
      iseqv := ⟨fun _ => ⟨0, rfl⟩, fun {a b} ⟨k, hk⟩ => ⟨k * Function.minimalPeriod f a - k, by
          rw [← hk, ← Function.iterate_add_apply,
            Nat.sub_add_cancel (Nat.le_mul_of_pos_right k (hpos a)), mul_comm]
          exact ((Function.isPeriodicPt_minimalPeriod f a).mul_const k).eq⟩,
        fun {a b c} ⟨k, hk⟩ ⟨l, hl⟩ => ⟨l + k, by rw [Function.iterate_add_apply, hk, hl]⟩⟩ }
  let := Fintype.ofFinite α
  refine ⟨Finset.univ.image fun a => (Quotient.mk s a).out, fun a =>
    ⟨(Quotient.mk s a).out, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a), Quotient.mk_out a⟩,
      ?_⟩⟩
  rintro a₁ ⟨ha₁, k, hk⟩
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ha₁
  have h1 : Quotient.mk s (Quotient.mk s b).out = Quotient.mk s a := Quotient.sound ⟨k, hk⟩
  rw [Quotient.out_eq] at h1
  rw [h1]

section

lemma swap_eq_swap_iff_pair {α : Type*} [DecidableEq α] [Fintype α] {x y z t : α}
    (hxy : x ≠ y) (hzt : z ≠ t) :
    Equiv.swap x y = Equiv.swap z t ↔ ({x, y} : Set α) = {z, t} := by
  constructor
  · intro h
    have h' := congrArg Equiv.Perm.supportFinset h
    rw [Equiv.Perm.supportFinset_swap hxy, Equiv.Perm.supportFinset_swap hzt] at h'
    rw [← Finset.coe_pair, ← Finset.coe_pair, h']
  · intro h
    have hx : x ∈ ({z, t} : Set α) := h ▸ Set.mem_insert x {y}
    have hy : y ∈ ({z, t} : Set α) := h ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · exact Equiv.swap_comm _ _
    · exact absurd rfl hxy

end

end CFSG
