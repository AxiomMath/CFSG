module

public import Mathlib.Data.Finset.Insert
public import Init.BinderNameHint
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Data.Fintype.Card

/-!
# Supplementary lemmas for `Mathlib.Data.Finset.Insert`

Lemmas about notions from `Mathlib.Data.Finset.Insert` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem subset_singleton_or_of_subset_pair {α : Type*} [DecidableEq α] {a b : α}
    {I : Finset α} (hI : I ⊆ {a, b}) (hne : I ≠ {a, b}) : I ⊆ {a} ∨ I ⊆ {b} := by
  by_cases hb : b ∈ I
  · right
    intro j hj
    rcases Finset.mem_insert.1 (hI hj) with rfl | h
    · exfalso
      exact hne (Finset.Subset.antisymm hI (by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hj
        · rw [Finset.mem_singleton.1 hx]
          exact hb))
    · exact h
  · left
    intro j hj
    rcases Finset.mem_insert.1 (hI hj) with rfl | h
    · exact Finset.mem_singleton_self _
    · rw [Finset.mem_singleton.1 h] at hj
      exact absurd hj hb

section

theorem sorted_triple_unique {a b c a' b' c' : ℕ}
    (h1 : a < b) (h2 : b < c) (h1' : a' < b') (h2' : b' < c')
    (h : ({a, b, c} : Finset ℕ) = {a', b', c'}) : a = a' ∧ b = b' ∧ c = c' := by
  have key : ∀ x ∈ ({a, b, c} : Finset ℕ), x = a ∨ x = b ∨ x = c := by
    intro x hx
    simpa using hx
  have key' : ∀ x ∈ ({a', b', c'} : Finset ℕ), x = a' ∨ x = b' ∨ x = c' := by
    intro x hx
    simpa using hx
  have haa : a = a' := by
    have h1 : a ≤ a' := by
      rcases key a' (by rw [h]; simp) with rfl | rfl | rfl <;> omega
    have h2 : a' ≤ a := by
      rcases key' a (by rw [← h]; simp) with rfl | rfl | rfl <;> omega
    omega
  have hbb : b = b' := by
    rcases key b' (by rw [h]; simp) with hba | hbb | hbc
    · omega
    · omega
    · exfalso
      rcases key c' (by rw [h]; simp) with hca | hcb | hcc <;> omega
  refine ⟨haa, hbb, ?_⟩
  rcases key c' (by rw [h]; simp) with hca | hcb | hcc <;> omega

section

variable {d : ℕ}

theorem exists_not_mem_pair (hd : 3 ≤ d) (i j : Fin d) :
    ∃ m : Fin d, m ∉ ({i, j} : Finset (Fin d)) := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin d)) ⊆ ({i, j} : Finset (Fin d)) :=
    fun m _ => h m
  have hle : d ≤ ({i, j} : Finset (Fin d)).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have h2 : ({i, j} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
  omega

end

section

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma disjoint_triples {a b c d e f : Fin n}
    (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) :
    Disjoint ({a, b, c} : Finset (Fin n)) ({d, e, f} : Finset (Fin n)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals tauto

omit [NeZero n] in
lemma not_mem_triple {a b c x : Fin n} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    x ∉ ({a, b, c} : Finset (Fin n)) := by
  intro h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  tauto

end

end

end CFSG
