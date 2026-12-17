module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Projectivization.PSL.PSL2`

Lemmas about notions from `Mathlib.LinearAlgebra.Projectivization.PSL.PSL2` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped commutatorElement in
theorem alternatingGroup_six_isPerfect : Group.IsPerfect ↥(alternatingGroup (Fin 6)) := by
  have hs : IsSimpleGroup ↥(alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  rw [Group.isPerfect_def]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator ↥(alternatingGroup (Fin 6))) with
    h | h
  · exfalso
    let a : ↥(alternatingGroup (Fin 6)) := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
      simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul]⟩
    let b : ↥(alternatingGroup (Fin 6)) := ⟨Equiv.swap 0 1 * Equiv.swap 0 3, by
      simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul]⟩
    have hab : a * b ≠ b * a := by decide
    have : ⁅a, b⁆ ∈ commutator ↥(alternatingGroup (Fin 6)) := by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact hab this
  · exact h

theorem alternating_isPerfect {n : ℕ} (hn : 5 ≤ n) :
    Group.IsPerfect (alternatingGroup (Fin n)) :=
  ⟨commutator_alternatingGroup_eq_top (by simpa using hn)⟩

theorem five_le_of_perfect_mulEquiv_alternatingGroup {X : Type*} [Group X] [Group.IsPerfect X]
    [Nontrivial X] {m : ℕ} (e : X ≃* alternatingGroup (Fin m)) : 5 ≤ m := by
  by_contra h5
  have hsolv : Group.IsSolvable (alternatingGroup (Fin m)) :=
    alternatingGroup.isSolvable (by rw [Nat.card_fin]; omega)
  have : Group.IsSolvable X :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  exact Group.IsPerfect.not_isSolvable X this

theorem isPerfect_alternatingGroup {n : ℕ} (hn : 2 ≤ n) :
    Group.IsPerfect (alternatingGroup (Fin (2 * n + 1))) := by
  refine ⟨commutator_alternatingGroup_eq_top ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

theorem isPerfect_alternatingGroup_five : Group.IsPerfect (alternatingGroup (Fin 5)) :=
  ⟨commutator_alternatingGroup_eq_top (by simp)⟩

theorem isPerfect_sl2 {F : Type} [Field F] [Finite F] (h4 : 4 ≤ Nat.card F) :
    Group.IsPerfect (Matrix.SpecialLinearGroup (Fin 2) F) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨a, -, ha⟩ : ∃ a ∈ (Finset.univ : Finset F), a ∉ ({0, 1, -1} : Finset F) :=
    Finset.exists_mem_notMem_of_card_lt_card (by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact lt_of_le_of_lt Finset.card_le_three (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  obtain ⟨ha0, ha1, ha2⟩ := ha
  refine ⟨Matrix.SL2.commutator_eq_top ha0 fun h => ?_⟩
  rcases sq_eq_one_iff.mp h with h | h
  · exact ha1 h
  · exact ha2 h

theorem not_isPerfect_alternating_four : ¬ Group.IsPerfect (alternatingGroup (Fin 4)) := by
  intro h
  have h1 := alternatingGroup.kleinFour_eq_commutator (α := Fin 4) (by simp)
  rw [Group.isPerfect_def.1 h] at h1
  have h2 := alternatingGroup.kleinFour_card_of_card_eq_four (α := Fin 4) (by simp)
  rw [h1, Subgroup.card_top, alternatingGroup.card_of_card_eq_four (by simp)] at h2
  norm_num at h2

section

variable {G : Type*} [Group G]

theorem isPerfect_five (e : G ≃* ↥(alternatingGroup (Fin 5))) : Group.IsPerfect G := by
  have h : Group.IsPerfect ↥(alternatingGroup (Fin 5)) :=
    Group.isPerfect_def.2 (commutator_alternatingGroup_eq_top (by simp))
  exact Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective

end

end CFSG
