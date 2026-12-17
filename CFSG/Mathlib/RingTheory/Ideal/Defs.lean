module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Ideal.Defs`

Lemmas about notions from `Mathlib.RingTheory.Ideal.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem S6_normal_two_group (N : Subgroup (Equiv.Perm (Fin 6))) [N.Normal]
    (hp : ∀ x ∈ N, ∃ k : ℕ, x ^ 2 ^ k = 1) : N = ⊥ := by
  by_contra hne
  have hnt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).2 hne
  have hle := Equiv.Perm.alternatingGroup_le_of_normal (by simp) hnt
  set c : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 1 2 with hcdef
  have hcA : c ∈ alternatingGroup (Fin 6) := by
    rw [Equiv.Perm.mem_alternatingGroup, hcdef, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    decide
  obtain ⟨k, hk⟩ := hp c (hle hcA)
  have h3 : c ^ 3 = 1 := by rw [hcdef]; decide
  have h1 : c ≠ 1 := by rw [hcdef]; decide
  have ho : orderOf c = 3 := orderOf_eq_prime h3 h1
  have hd : 3 ∣ 2 ^ k := ho ▸ orderOf_dvd_of_pow_eq_one hk
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
  omega

section

theorem eq_one_of_mem_center_of_pow_prime_pow {K : Type*} [Group K] {p : ℕ}
    (hcen : ∀ z ∈ Subgroup.center K, z ^ p = 1 → z = 1) {x : K} {k : ℕ} :
    x ∈ Subgroup.center K → x ^ p ^ k = 1 → x = 1 := by
  induction k generalizing x with
  | zero => intro _ h; simpa using h
  | succ k ih =>
    intro hx hk
    refine hcen x hx (ih (pow_mem hx p) ?_)
    rw [← pow_mul, ← pow_succ']
    exact hk

section

open Matrix
variable {L : Type} [Field L]

theorem u6E_extend_apply_last {μ : Subgroup Lˣ} (x : Fin 2 → μ) :
    Function.ExtendByOne.hom μ (Fin.castSucc : Fin 2 → Fin 3) x 2 = 1 := by
  rw [show Function.ExtendByOne.hom μ (Fin.castSucc : Fin 2 → Fin 3) x 2 =
      Function.extend (Fin.castSucc : Fin 2 → Fin 3) x 1 2 from rfl]
  exact Function.extend_apply' _ _ _ (by
    rintro ⟨i, hi⟩
    have h := congrArg Fin.val hi
    simp at h
    omega)

end

section

open scoped commutatorElement Matrix
open Multiplicative
variable {G : Type} [Group G]

end

end

end CFSG
