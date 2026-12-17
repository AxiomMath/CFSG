module

public import CFSG.Quasithin.Background.C126NatDSL2
public import CFSG.Quasithin.Background.C126NatSL2
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Quasithin.C126.Nat

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin
open scoped MatrixGroups commutatorElement

section Field

variable {F : Type} [Field F] [Finite F]

end Field

section Commutator

variable {Γ : Type*} [Group Γ]

theorem conj_mem_commutator_of_mem_left {S A : Subgroup Γ} {s : Γ} (hs : s ∈ S) {y : Γ}
    (hy : y ∈ (⁅S, A⁆ : Subgroup Γ)) : s * y * s⁻¹ ∈ (⁅S, A⁆ : Subgroup Γ) := by
  induction hy using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨u, hu, a, ha, rfl⟩ := hz
    have e : s * ⁅u, a⁆ * s⁻¹ = ⁅s * u, a⁆ * ⁅s, a⁆⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact mul_mem (Subgroup.commutator_mem_commutator (mul_mem hs hu) ha)
      (inv_mem (Subgroup.commutator_mem_commutator hs ha))
  | one => simp
  | mul y z _ _ hy hz =>
    have : s * (y * z) * s⁻¹ = (s * y * s⁻¹) * (s * z * s⁻¹) := by group
    rw [this]
    exact mul_mem hy hz
  | inv y _ hy =>
    have : s * y⁻¹ * s⁻¹ = (s * y * s⁻¹)⁻¹ := by group
    rw [this]
    exact inv_mem hy

end Commutator

section Perfectness

variable {F : Type} [Field F] [Finite F]

theorem commutator_eq_of_ne_bot [CharP F 2] (h : 4 ≤ Nat.card F) {Γ : Type*} [Group Γ]
    {L A : Subgroup Γ} (e : ↥L ≃* SL(2, F)) (hAL : A ≤ L) (hA : A ≠ ⊥) : ⁅L, A⁆ = L := by
  have hsimple := isSimpleGroup_SL_two_of_charTwo (K := F) h
  have hML : ⁅L, A⁆ ≤ L := comm_le_of_le_normalizer (hAL.trans Subgroup.le_normalizer)
  have hnorm : (⁅L, A⁆.subgroupOf L).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hML).2 (Subgroup.normalizer_commutator_ge_left L A)
  have hN' : ((⁅L, A⁆.subgroupOf L).map e.toMonoidHom).Normal := hnorm.map _ e.surjective
  have := hN'
  rcases hsimple.eq_bot_or_eq_top_of_normal ((⁅L, A⁆.subgroupOf L).map e.toMonoidHom) with h0 | h1
  · exfalso
    refine hA (eq_bot_iff.2 fun a ha => ?_)
    have hcomm : ∀ l : ↥L, (l : Γ) * a = a * l := fun l => by
      have hmem : (⟨⁅(l : Γ), a⁆, hML (Subgroup.commutator_mem_commutator l.2 ha)⟩ : ↥L) ∈
          ⁅L, A⁆.subgroupOf L := Subgroup.commutator_mem_commutator l.2 ha
      have h1 : e ⟨⁅(l : Γ), a⁆, _⟩ ∈ (⁅L, A⁆.subgroupOf L).map e.toMonoidHom := ⟨_, hmem, rfl⟩
      rw [h0, Subgroup.mem_bot] at h1
      have h2 : (⟨⁅(l : Γ), a⁆, hML (Subgroup.commutator_mem_commutator l.2 ha)⟩ : ↥L) = 1 :=
        e.injective (h1.trans (map_one e).symm)
      exact commutatorElement_eq_one_iff_mul_comm.1 (congrArg Subtype.val h2)
    have hz : e ⟨a, hAL ha⟩ ∈ Subgroup.center SL(2, F) := by
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨l, rfl⟩ := e.surjective g
      rw [← map_mul, ← map_mul]
      exact congrArg e (Subtype.ext (hcomm l))
    rw [center_SL2_eq_bot', Subgroup.mem_bot] at hz
    have : (⟨a, hAL ha⟩ : ↥L) = 1 := e.injective (hz.trans (map_one e).symm)
    exact congrArg Subtype.val this
  · refine le_antisymm hML fun l hl => ?_
    have hmem : e ⟨l, hl⟩ ∈ (⁅L, A⁆.subgroupOf L).map e.toMonoidHom := h1 ▸ Subgroup.mem_top _
    obtain ⟨m, hm, hme⟩ := hmem
    have hmeq : m = ⟨l, hl⟩ := e.injective hme
    rw [hmeq] at hm
    exact hm

end Perfectness

section Sylow

variable {F : Type} [Field F] [Finite F]

theorem card_sylow_of_equiv_sl2 {Γ : Type*} [Group Γ] [Finite Γ] {L S : Subgroup Γ} {n : ℕ}
    (hn : 1 ≤ n) (hF : Nat.card F = 2 ^ n) (e : ↥L ≃* SL(2, F)) (hS : IsSylowTwoOf S L) :
    Nat.card S = 2 ^ n := by
  rw [hS.card_eq]
  unfold twoPart
  rw [Nat.card_congr e.toEquiv, factorization_card_sl2 hn hF]

end Sylow

end CFSG.Quasithin.C126.Nat
