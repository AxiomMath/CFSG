module

public import CFSG.HardMathSupport.Lang.E6Descent.OuterFixedE6Fixed

public section

namespace CFSG.HardMathSupport.Malle.E27Lie

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

theorem false_of_dvd_twentySeven {K : Type} [Group K] [Finite K] (u : MulAut K)
    (hQ : ∀ Q : Subgroup K, (∀ x ∈ Q, u x = x) → IsPGroup 3 Q → Nat.card Q ≤ 9)
    (h : 27 ∣ Nat.card (fixedSubgroup u)) : False := by
  obtain ⟨Q, hfix, hQ3, hcard⟩ := exists_fixed_three_subgroup_of_dvd u h
  have := hQ Q hfix hQ3
  omega

section


theorem card_adjointGroup_dvd_card_fixedSubgroup {τ : Tag} {M : Type} [Field M] [Finite M]
    (σ : M ≃+* M) :
    Nat.card (adjointGroup τ (fixSubfield σ)) ∣
      Nat.card (fixedSubgroup (entrywiseAdjointAut τ σ)) := by
  rw [CFSG.HardMathSupport.Lang.E6Descent.card_fixedSubgroup_entrywiseAdjointAut,
    Nat.card_congr (fixedFieldImageEquiv (τ := τ) σ).toEquiv]
  exact Subgroup.card_dvd_of_le fixedFieldImage_le

end

end CFSG.HardMathSupport.Malle.E27Lie
