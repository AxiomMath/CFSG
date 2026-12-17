module

import CFSG.GroupTheory.Fitting.SelfCentralizingComponent
public import CFSG.GroupTheory.LocalCores.Layer.CentralExtension
public import CFSG.GroupTheory.LocalCores.PrimeSetCore
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Shared.Mathlib.Algebra.Group.End

public section

namespace CFSG.ComponentClassification.SmallLocal

open Subgroup CFSG.LocalCores

variable {S : Type*} [Group S]

theorem almost_simple_inner_generalized_fitting [Finite S] [IsSimpleGroup S]
    (hS : ∃ a b : S, a * b ≠ b * a) (B : Subgroup (MulAut S))
    (hB : (MulAut.conj : S →* MulAut S).range ≤ B) :
    centralizer (((MulAut.conj : S →* MulAut S).range.subgroupOf B : Subgroup B) : Set B) = ⊥ ∧
      fittingSubgroup B = ⊥ ∧ layer B = (MulAut.conj : S →* MulAut S).range.subgroupOf B ∧
      generalizedFitting B = (MulAut.conj : S →* MulAut S).range.subgroupOf B ∧
      Nonempty ((MulAut.conj : S →* MulAut S).range.subgroupOf B ≃* S) := by
  obtain ⟨hQ, hZ⟩ := isQuasisimple_of_isSimpleGroup hS
  have hinj := conj_injective_of_center_bot hZ
  have : Finite (MulAut S) :=
    Finite.of_injective (fun f : MulAut S => (f : S → S)) fun f g h => MulEquiv.ext (congrFun h)
  set I := (MulAut.conj : S →* MulAut S).range.subgroupOf B with hI
  let e : I ≃* S := (subgroupOfEquivOfLe hB).trans (MonoidHom.ofInjective hinj).symm
  have hcent : centralizer (I : Set B) = ⊥ := by
    refine eq_bot_iff.mpr fun β hβ => (mem_bot).mpr (Subtype.ext (MulEquiv.ext fun s => ?_))
    have hmem : (⟨MulAut.conj s, hB ⟨s, rfl⟩⟩ : B) ∈ I := mem_subgroupOf.mpr ⟨s, rfl⟩
    have hcomm := congrArg Subtype.val (mem_centralizer_iff.mp hβ _ hmem)
    have h1 : (β : MulAut S) * MulAut.conj s * (β : MulAut S)⁻¹ = MulAut.conj s := by
      change MulAut.conj s * (β : MulAut S) = (β : MulAut S) * MulAut.conj s at hcomm
      rw [← hcomm, mul_inv_cancel_right]
    rw [Fischer.mul_conj_mul_inv] at h1
    exact hinj h1
  have hIn : I.Normal := mulAut_conj_range_normal.subgroupOf B
  have hIc : IsComponent I := ⟨isQuasisimple_of_mulEquiv e.symm hQ, hIn.isSubnormal⟩
  exact ⟨hcent, fittingSubgroup_eq_bot_of_isComponent_of_centralizer_eq_bot I hIc hcent,
    layer_eq_of_isComponent_of_centralizer_eq_bot I hIc hcent,
    generalizedFitting_eq_of_isComponent_of_centralizer_eq_bot I hIc hcent, ⟨e⟩⟩

end CFSG.ComponentClassification.SmallLocal

end

namespace CFSG.ComponentClassification.FooteLit

public theorem pRank_le_one_of_card_le_two {Y : Type*} [Group Y] [Finite Y] (h : Nat.card Y ≤ 2) :
    CFSG.pRank 2 Y ≤ 1 := by
  apply csSup_le'
  rintro r ⟨E, -, hcard⟩
  have h1 : 2 ^ r ≤ 2 ^ 1 := by
    rw [← hcard, pow_one]
    exact (Subgroup.card_le_card_group E).trans h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1

end CFSG.ComponentClassification.FooteLit
