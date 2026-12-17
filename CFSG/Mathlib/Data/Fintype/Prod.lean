module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Ineq

/-!
# Supplementary lemmas for `Mathlib.Data.Fintype.Prod`

Lemmas about notions from `Mathlib.Data.Fintype.Prod` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_filter_k : ((Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)).filter fun v =>
    (v.2.1 = 1 ∧ v.2.2 = 0) ∨ (v.2.1 = 0 ∧ v.2.2 = 1)).card = 4 := by decide

theorem card_filter_tk : ((Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)).filter fun v =>
    (v.2.1 = 1 ∧ v.2.2 = 0) ∨ (v.2.1 = 1 ∧ v.2.2 = 1)).card = 4 := by decide

theorem card_pairs_lt (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  classical
  rw [Fintype.card_subtype]
  have h1 : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card
      = ∑ i : Fin n, (Finset.Ioi i).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext j
    simp
  rw [h1]
  simp only [Fin.card_Ioi]
  have h2 : ∑ i : Fin n, (n - 1 - (i : ℕ)) = ∑ i ∈ Finset.range n, (n - 1 - i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n]
  rw [h2, Finset.sum_range_reflect (fun i => i) n]
  have := Finset.sum_range_id_mul_two n
  omega

theorem four_dvd_filter : ∀ P : Fin 2 → Fin 2 → Bool,
    4 ∣ ((Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2 × Fin 2)).filter
      fun v => P v.2.2.1 v.2.2.2).card := by decide

end CFSG
