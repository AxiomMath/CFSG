module

public import Mathlib.Data.Fintype.Perm
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.Data.Fintype.Perm`

Lemmas about notions from `Mathlib.Data.Fintype.Perm` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_fix_conj {n : ℕ} (c r : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun p => (c * r * c⁻¹) p = p).card =
      (Finset.univ.filter fun p => r p = p).card := by
  refine Finset.card_equiv (c⁻¹ : Equiv.Perm (Fin n)) fun p => ?_
  rw [Finset.mem_filter, Finset.mem_filter, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    have := congrArg (c⁻¹ : Equiv.Perm (Fin n)) h
    simpa using this
  · intro h
    rw [h]
    simp

theorem conj_fixed_card (c r : Equiv.Perm (Fin 1782)) :
    (Finset.univ.filter fun p => (c * r * c⁻¹) p = p).card =
      (Finset.univ.filter fun p => r p = p).card := by
  refine Finset.card_equiv (c⁻¹ : Equiv.Perm (Fin 1782)) fun p => ?_
  rw [Finset.mem_filter, Finset.mem_filter, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    have := congrArg (c⁻¹ : Equiv.Perm (Fin 1782)) h
    simpa using this
  · intro h
    rw [h]
    simp

open Equiv Equiv in
theorem mem_perms6 (a : Perm (Fin 6)) : a ∈ permsOfList (List.finRange 6) :=
  mem_permsOfList_of_mem fun x _ => List.mem_finRange x

section

variable {X : Type*}

theorem map_perm_mul (σ τ : Equiv.Perm X) (B : Finset X) :
    B.map (σ * τ).toEmbedding = (B.map τ.toEmbedding).map σ.toEmbedding := by
  rw [Finset.map_map]; rfl

end

section

variable {n : ℕ}

theorem perm_eq_one_of_map_eq (hn : 5 ≤ n) {σ : Equiv.Perm (Fin n)}
    (h : ∀ α : Finset (Fin n), α.card = 4 → α.map σ.toEmbedding = α) : σ = 1 := by
  refine Equiv.ext fun x => ?_
  by_contra hx
  have hc : 3 ≤ (Finset.univ \ {x, σ x}).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_two (a := x) (b := σ x)
    omega
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hc
  have hxt : x ∉ t := fun hx' => by simpa using ht hx'
  have hα : (insert x t).card = 4 := by rw [Finset.card_insert_of_notMem hxt, htc]
  have hmem : σ x ∈ (insert x t).map σ.toEmbedding :=
    Finset.mem_map_of_mem _ (Finset.mem_insert_self x t)
  rw [h _ hα, Finset.mem_insert] at hmem
  rcases hmem with h1 | h1
  · exact hx h1
  · simpa using ht h1

end

section

theorem lk0xttb_permCongr_one {R N : ℕ} (h : R = N) :
    (finCongr h).permCongr (1 : Equiv.Perm (Fin R)) = (1 : Equiv.Perm (Fin N)) := by
  subst h
  rfl

end

end CFSG
