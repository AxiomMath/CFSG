module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Mathlib.Order.CompletePartialOrder
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.SpecificGroups.Alternating.Simple`

Lemmas about notions from `Mathlib.GroupTheory.SpecificGroups.Alternating.Simple` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem eq_bot_of_normal_two_group_of_preprimitive {G X : Type*} [Group G] [Finite G] [MulAction G X] [Finite X]
    [FaithfulSMul G X] (hprim : MulAction.IsPreprimitive G X) (hX : ∀ j, Nat.card X ≠ 2 ^ j)
    {N : Subgroup G} [N.Normal] (hN : IsPGroup 2 N) : N = ⊥ := by
  rw [eq_bot_iff]
  intro n hn
  rw [Subgroup.mem_bot]
  apply eq_of_smul_eq_smul (α := X)
  intro x
  rw [one_smul]
  have hB := MulAction.IsBlock.orbit_of_normal (G := G) (N := N) x
  rcases hprim.isTrivialBlock_of_isBlock hB with hsub | huniv
  · exact hsub (MulAction.mem_orbit x (⟨n, hn⟩ : N)) (MulAction.mem_orbit_self x)
  · exfalso
    have hcard : (MulAction.orbit N x).ncard = Nat.card X := by
      rw [huniv, Set.ncard_univ]
    have hdvd : (MulAction.orbit N x).ncard ∣ Nat.card N := by
      rw [← MulAction.index_stabilizer N x]
      exact Subgroup.index_dvd_card _
    rw [hcard] at hdvd
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := hN.exists_card_eq
    rw [hk] at hdvd
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    exact hX j hj

theorem not_isSolvable_alt_six : ¬ Group.IsSolvable (alternatingGroup (Fin 6)) := by
  intro h
  refine Equiv.Perm.not_isSolvable (Fin 6) ?_ (Group.isSolvable_of_ker_le_range
    (alternatingGroup (Fin 6)).subtype (Equiv.Perm.sign (α := Fin 6)) fun σ hσ => ⟨⟨σ, hσ⟩, rfl⟩)
  rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card]
  norm_num

theorem not_isSolvable_alternatingGroup_five : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hnc : ¬ ∀ a b : alternatingGroup (Fin 5), a * b = b * a := by decide +kernel
  exact fun h => hnc (IsSimpleGroup.comm_iff_isSolvable.2 h)

section

open scoped commutatorElement in
open Subgroup in
theorem gl65_mem_centralizer_of_fixing {X : Type} [Group X] {f : ℕ} (hf : f.Prime)
    (hf3 : f ≠ 3) {F : Subgroup X} {D : Subgroup F}
    (hfix : IsPGroup f (fixingSubgroup (MulAut F) (D : Set F))) {r : X}
    (hrN : r ∈ normalizer (F : Set X)) (hr3 : ∃ m : ℕ, r ^ 3 ^ m = 1)
    (hrD : ∀ d ∈ D, (d : X) * r = r * (d : X)) : r ∈ centralizer (F : Set X) := by
  set φ : MulAut F := F.normalizerMonoidHom ⟨r, hrN⟩ with hφ
  have hφapp : ∀ g : F, ((φ g : F) : X) = r * g * r⁻¹ := fun _ => rfl
  have hmem : φ ∈ fixingSubgroup (MulAut F) (D : Set F) := by
    rw [mem_fixingSubgroup_iff (MulAut F)]
    intro d hd
    apply Subtype.ext
    change ((φ d : F) : X) = d
    rw [hφapp, ← hrD d hd, mul_inv_cancel_right]
  obtain ⟨n, hn⟩ := hfix ⟨φ, hmem⟩
  have hn' : φ ^ f ^ n = 1 := congrArg Subtype.val hn
  obtain ⟨m, hm⟩ := hr3
  have hm' : φ ^ 3 ^ m = 1 := by
    have h1 : (⟨r, hrN⟩ : normalizer (F : Set X)) ^ 3 ^ m = 1 := Subtype.ext (by simpa using hm)
    rw [hφ, ← map_pow, h1, map_one]
  have hcop : Nat.Coprime (f ^ n) (3 ^ m) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hf Nat.prime_three).2 hf3)
  have hφ1 : φ = 1 := by
    rw [← orderOf_eq_one_iff]
    exact Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hn')
      (orderOf_dvd_of_pow_eq_one hm')
  rw [mem_centralizer_iff]
  intro x hx
  have h2 : ((φ ⟨x, hx⟩ : F) : X) = x := by rw [hφ1]; rfl
  rw [hφapp] at h2
  exact (mul_inv_eq_iff_eq_mul.1 h2).symm

theorem not_isSolvable_alt {n : ℕ} (hn : 5 ≤ n) :
    ¬ Group.IsSolvable ↥(alternatingGroup (Fin n)) := by
  intro h
  have : IsMulCommutative (Equiv.Perm (Fin n) ⧸ alternatingGroup (Fin n)) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr alternatingGroup.commutator_perm_le
  have := Group.isSolvable_of_subgroup_quotient (alternatingGroup (Fin n))
  refine Equiv.Perm.not_isSolvable (Fin n) ?_ this
  rw [Cardinal.mk_fin]
  exact_mod_cast hn

end

end CFSG
