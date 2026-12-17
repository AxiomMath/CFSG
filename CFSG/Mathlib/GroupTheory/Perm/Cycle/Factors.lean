module

public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Perm.Cycle.Factors`

Lemmas about notions from `Mathlib.GroupTheory.Perm.Cycle.Factors` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Equiv Equiv.Perm
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem card_support_of_mem_cycleFactorsFinset {g : Perm α} (hg : g * g = 1)
    {c : Perm α} (hc : c ∈ g.cycleFactorsFinset) : c.supportFinset.card = 2 := by
  obtain ⟨hcyc, hcg⟩ := mem_cycleFactorsFinset_iff.1 hc
  have hsq : c ^ 2 = 1 := by
    ext x
    by_cases hx : x ∈ c.supportFinset
    · have hcx : c x ∈ c.supportFinset := apply_mem_supportFinset.2 hx
      rw [sq, mul_apply, hcg _ hcx, hcg _ hx]
      exact DFunLike.congr_fun hg x
    · rw [sq, mul_apply, notMem_supportFinset_iff.1 hx, notMem_supportFinset_iff.1 hx]
      rfl
  have h2 : orderOf c = 2 := orderOf_eq_prime hsq hcyc.ne_one
  rw [← hcyc.orderOf, h2]

end

section

open scoped commutatorElement
open Equiv Equiv.Perm
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem orderOf_cycleOf_eq {p : ℕ} (hp : p.Prime) {σ : Perm α} (hσ : σ ^ p = 1) {y : α}
    (hy : σ y ≠ y) : orderOf (σ.cycleOf y) = p := by
  have h1 : orderOf (σ.cycleOf y) ∣ p :=
    (orderOf_cycleOf_dvd_orderOf σ y).trans (orderOf_dvd_of_pow_eq_one hσ)
  rcases (Nat.dvd_prime hp).1 h1 with h | h
  · exact absurd (orderOf_eq_one_iff.1 h) (isCycle_cycleOf σ hy).ne_one
  · exact h

end

end CFSG
