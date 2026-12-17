module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Data.Fintype.Card

/-!
# Supplementary lemmas for `Mathlib.Data.Fintype.Basic`

Lemmas about notions from `Mathlib.Data.Fintype.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem compl_pair_nonempty {n : ℕ} (hn : 3 ≤ n) (a a' : Fin n) :
    ({a, a'} : Finset (Fin n))ᶜ.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
  have h2 := Finset.card_le_two (a := a) (b := a')
  rw [h, Finset.card_univ, Fintype.card_fin] at h2
  omega

theorem map_compl_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    (sᶜ).map e.toEmbedding = (s.map e.toEmbedding)ᶜ := by
  ext x
  simp only [Finset.mem_map, Finset.mem_compl, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    exact hy (e.injective hzy ▸ hz)
  · intro hx
    exact ⟨e.symm x, fun h => hx ⟨e.symm x, h, by simp⟩, by simp⟩

section

variable {m : ℕ} {n : ℕ}

theorem qTwoChartHub_extendDomain_swap (ε0 : Fin m ↪ Fin (n + 1)) (i j : Fin m) :
    (Equiv.swap i j).extendDomain (Equiv.ofInjective ε0 ε0.injective) =
      Equiv.swap (ε0 i) (ε0 j) := by
  classical
  apply Equiv.ext
  intro y
  by_cases hy : y ∈ Set.range ε0
  · obtain ⟨k, hk⟩ := hy
    rw [← hk]
    change (Equiv.swap i j).extendDomain (Equiv.ofInjective ε0 ε0.injective)
        (Equiv.ofInjective ε0 ε0.injective k) = Equiv.swap (ε0 i) (ε0 j) (ε0 k)
    rw [Equiv.Perm.extendDomain_apply_image]
    change ε0 (Equiv.swap i j k) = Equiv.swap (ε0 i) (ε0 j) (ε0 k)
    rcases eq_or_ne k i with h | h
    · subst h
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    rcases eq_or_ne k j with h' | h'
    · subst h'
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h h', Equiv.swap_apply_of_ne_of_ne]
      · intro hx
        exact h (ε0.injective hx)
      · intro hx
        exact h' (ε0.injective hx)
  · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hy]
    exact (Equiv.swap_apply_of_ne_of_ne (fun h => hy ⟨i, h.symm⟩)
      (fun h => hy ⟨j, h.symm⟩)).symm

end

end CFSG
