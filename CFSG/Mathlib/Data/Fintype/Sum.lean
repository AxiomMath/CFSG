module

public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Sum.Basic
public import Init.SimpLemmas
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Fintype.BigOperators

/-!
# Supplementary lemmas for `Mathlib.Data.Fintype.Sum`

Lemmas about notions from `Mathlib.Data.Fintype.Sum` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_two_sum_two : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by
  simp [Fintype.card_sum]

theorem omqnfdf_card_sum {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
    (Finset.univ.filter fun x : Fin m ⊕ Fin m => p (Sum.elim id id x)).card =
      2 * (Finset.univ.filter p).card := by
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, id_eq]
  rw [two_mul]
  congr 1

end CFSG
