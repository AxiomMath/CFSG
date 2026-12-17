module

public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Tactic.Push

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Pi.Torsion`

Lemmas about notions from `Mathlib.Algebra.Group.Pi.Torsion` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_mulSingle_of_pairwise {n : ℕ} {M : Type*} [Group M] {v : Fin n → M}
    (hv : v ≠ 1) (h : ∀ i j : Fin n, i ≠ j → v i = 1 ∨ v j = 1) :
    ∃ i : Fin n, ∃ u : M, u ≠ 1 ∧ v = Pi.mulSingle i u := by
  classical
  have hex : ∃ i, v i ≠ 1 := by
    by_contra hc
    push Not at hc
    exact hv (funext fun i => by simpa using hc i)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, v i, hi, ?_⟩
  funext t
  by_cases ht : t = i
  · subst ht; simp
  · have hne : i ≠ t := fun hh => ht hh.symm
    rcases h i t hne with h1 | h1
    · exact absurd h1 hi
    · simp [Pi.mulSingle_eq_of_ne ht, h1]

end CFSG
