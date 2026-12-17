module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Init.Core
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.Algebra.Category.Grp.FiniteGrp`

Lemmas about notions from `Mathlib.Algebra.Category.Grp.FiniteGrp` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_odd_pow_two {M : Type*} [Group M] [Finite M] (y : M) :
    ∃ o : ℕ, Odd o ∧ ∃ e : ℕ, (y ^ o) ^ 2 ^ e = 1 := by
  obtain ⟨e, o, ho, hn⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos y).ne'
  refine ⟨o, ho, e, ?_⟩
  rw [← pow_mul, mul_comm, ← hn, pow_orderOf_eq_one]

theorem exists_odd_pow_two_elt {G : Type} [Group G] [Finite G] (w : G) :
    ∃ N : ℕ, Odd N ∧ ∃ e : ℕ, (w ^ N) ^ (2 ^ e) = 1 := by
  obtain ⟨e, N, hN, hwN⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos w).ne'
  refine ⟨N, hN, e, ?_⟩
  rw [← pow_mul, mul_comm N (2 ^ e), ← hwN, pow_orderOf_eq_one]

section

theorem exists_odd_pow_pow_two_pow_eq_one {H : Type*} [Group H] [Finite H] (k : H) :
    ∃ m t : ℕ, Odd m ∧ (k ^ m) ^ 2 ^ t = 1 := by
  obtain ⟨t, m, hm, hk⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos k).ne'
  exact ⟨m, t, hm, by rw [← pow_mul, mul_comm, ← hk, pow_orderOf_eq_one]⟩

end

end CFSG
