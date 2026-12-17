module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
public import Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.ClassicalModels

open Matrix
open scoped commutatorElement

theorem transvection_mem_commutator_of_three_le
    {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    {i j : Fin n} (hij : i ≠ j) (c : K) :
    SpecialLinearGroup.transvection hij c ∈
      commutator (SpecialLinearGroup (Fin n) K) := by
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
  have hword :
      ⁅SpecialLinearGroup.transvection hki.symm c,
        SpecialLinearGroup.transvection hkj (1 : K)⁆ =
        SpecialLinearGroup.transvection hij c := by
    simpa only [mul_one] using
      SpecialLinearGroup.commutatorElement_transvection hki.symm hkj hij c (1 : K)
  rw [← hword]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem specialLinear_commutator_eq_top_of_three_le
    {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    commutator (SpecialLinearGroup (Fin n) K) = ⊤ := by
  apply le_antisymm le_top
  rw [← SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field
    (ι := Fin n) (K := K)]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
  rw [TransvectionStruct.toSpecialLinearGroup_mk]
  exact transvection_mem_commutator_of_three_le hn hij c

theorem specialLinear_isPerfect_of_three_le
    {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    Group.IsPerfect (SpecialLinearGroup (Fin n) K) :=
  ⟨specialLinear_commutator_eq_top_of_three_le hn⟩

theorem exists_ne_zero_sq_ne_one_of_four_le_card
    (K : Type*) [Field K] [Finite K] (hK : 4 ≤ Nat.card K) :
    ∃ a : K, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  classical
  let _ := Fintype.ofFinite K
  by_contra h
  push Not at h
  have hsubset : (Finset.univ : Finset K) ⊆ {0, 1, -1} := by
    intro a _
    by_cases ha : a = 0
    · simp [ha]
    · have hs : a = 1 ∨ a = -1 := sq_eq_one_iff.mp (h a ha)
      rcases hs with rfl | rfl <;> simp
  have hbound := Finset.card_le_card hsubset
  have hsmall : ({0, 1, -1} : Finset K).card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  have : Nat.card K ≤ 3 := by
    simpa only [Nat.card_eq_fintype_card, Finset.card_univ] using hbound.trans hsmall
  omega

theorem specialLinear_isPerfect_two_of_four_le_card
    (K : Type*) [Field K] [Finite K] (hK : 4 ≤ Nat.card K) :
    Group.IsPerfect (SpecialLinearGroup (Fin 2) K) := by
  obtain ⟨a, ha, hs⟩ := exists_ne_zero_sq_ne_one_of_four_le_card K hK
  exact ⟨Matrix.SL2.commutator_eq_top ha hs⟩

end CFSG.ClassicalModels

end

namespace CFSG

open scoped MatrixGroups commutatorElement in
public theorem toGL_surjective_three :
    Function.Surjective (Matrix.SpecialLinearGroup.toGL : SL(3, ZMod 2) → GL (Fin 3) (ZMod 2)) :=
  fun A => by
  refine ⟨⟨A, ?_⟩, Units.ext rfl⟩
  have h : Matrix.GeneralLinearGroup.det A = 1 := Subsingleton.elim _ _
  have := congrArg Units.val h
  rwa [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one] at this

end CFSG

namespace CFSG.LocalAnalysis.WeakClosure81.KernSetting
open Subgroup
open scoped commutatorElement
variable {Y : Type*} [Group Y] [Finite Y]

public theorem kern_eq_of_perfect_of_pow_mem {X N : Subgroup Y} (hX : ⁅X, X⁆ = X) (hNX : N ≤ X)
    (hN : (N.subgroupOf X).Normal) (hpow : ∀ x ∈ X, ∃ k : ℕ, x ^ 2 ^ k ∈ N) : N = X := by
  have : Group.IsPerfect X := Subgroup.isPerfect_iff.mpr hX
  have := hN
  have hp : IsPGroup 2 (↥X ⧸ N.subgroupOf X) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨k, hk⟩ := hpow x x.2
      refine ⟨k, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact hk
  have : Group.IsNilpotent (↥X ⧸ N.subgroupOf X) := hp.isNilpotent
  have hsub : Subsingleton (↥X ⧸ N.subgroupOf X) := by
    by_contra hns
    have : Nontrivial (↥X ⧸ N.subgroupOf X) := not_subsingleton_iff_nontrivial.mp hns
    exact Group.IsPerfect.not_isNilpotent (↥X ⧸ N.subgroupOf X) inferInstance
  refine le_antisymm hNX fun x hx => ?_
  have h1 : (QuotientGroup.mk (⟨x, hx⟩ : X) : ↥X ⧸ N.subgroupOf X) = QuotientGroup.mk 1 :=
    Subsingleton.elim _ _
  rw [QuotientGroup.eq] at h1
  simpa [Subgroup.mem_subgroupOf] using h1

end CFSG.LocalAnalysis.WeakClosure81.KernSetting

namespace CFSG.ComponentClassification.GSThmB.Cent516
open CFSG
open Matrix
variable {K : Type} [Field K]

public theorem perfect_SL3 : Group.IsPerfect (SpecialLinearGroup (Fin 3) K) :=
  ClassicalModels.specialLinear_isPerfect_of_three_le (le_refl 3)

end CFSG.ComponentClassification.GSThmB.Cent516

namespace CFSG.ComponentClassification.GSThmB.Cent516

public theorem isPerfect_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Group.IsPerfect G₁]
    [Group.IsPerfect G₂] : Group.IsPerfect (G₁ × G₂) := by
  rw [Group.isPerfect_def, commutator_def, ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod,
    ← commutator_def, ← commutator_def, Group.IsPerfect.commutator_eq_top,
    Group.IsPerfect.commutator_eq_top]

end CFSG.ComponentClassification.GSThmB.Cent516
