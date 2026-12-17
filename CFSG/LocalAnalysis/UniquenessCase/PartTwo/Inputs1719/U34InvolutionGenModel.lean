module

public import CFSG.GH74.KGroups.FieldGF
public import CFSG.RankThree.PartTwo.KFacts.AutPSU
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryTransvectionGeneration

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

open CFSG.ClassicalGroups.UnitaryFlag CFSG.GH74.KGroups CFSG.LocalAnalysis.ComponentInitial
open CFSG.RankThree.PartTwo.KFacts

theorem unitaryFieldData_GF16 : UnitaryFieldData 2 2 GF16 :=
  ⟨Nat.prime_two, by norm_num, by rw [Nat.card_eq_fintype_card]; rfl⟩

@[expose] def U34InvGenInner : Prop :=
  ∃ t x₁ x₂ : unitarySU 2 2 GF16 3, t * t = 1 ∧ t ≠ 1 ∧
    Subgroup.closure {t * x₁⁻¹ * t * x₁, t * x₂⁻¹ * t * x₂} = ⊤

@[expose] def U34InvGenOuter : Prop :=
  ∃ y₁ y₂ : unitarySU 2 2 GF16 3,
    Subgroup.closure
      {(suField unitaryFieldData_GF16 unitaryFieldData_GF16.barEquiv y₁)⁻¹ * y₁,
        (suField unitaryFieldData_GF16 unitaryFieldData_GF16.barEquiv y₂)⁻¹ * y₂} = ⊤

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

end

namespace CFSG.LocalAnalysis.WeakClosure81.Asch6.U34
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.GH74.KGroups
open CFSG.RankThree.PartTwo.KFacts
open CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719
open CFSG.LocalAnalysis.ComponentInitial

public theorem suField_mul_self :
    suField unitaryFieldData_GF16 unitaryFieldData_GF16.barEquiv *
      suField unitaryFieldData_GF16 unitaryFieldData_GF16.barEquiv = 1 := by
  rw [← map_mul]
  have hbar2 : unitaryFieldData_GF16.barEquiv * unitaryFieldData_GF16.barEquiv = 1 := by
    ext c
    simp [UnitaryFieldData.barEquiv_apply, UnitaryFieldData.bar_bar]
  rw [hbar2, map_one]

end CFSG.LocalAnalysis.WeakClosure81.Asch6.U34
