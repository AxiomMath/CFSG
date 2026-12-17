module

public import CFSG.LocalAnalysis.ComponentInitial.FieldFourCoverMatrices
public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismData

namespace CFSG.ComponentClassification.RankTwoL3Even
open Matrix
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial
open LinearFlag
open FieldFourCover
open CFSG.LieType.Chevalley
open scoped commutatorElement
variable {F : Type} [Field F]

public theorem fieldAut_proj_unipU (σ : F ≃+* F) (a b c : F) :
    fieldAut 3 F σ (proj 3 F (unipU F a b c)) = proj 3 F (unipU F (σ a) (σ b) (σ c)) := by
  rw [fieldAut_proj]
  congr 1
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [Matrix.SpecialLinearGroup.map_apply_coe, coe_unipU, coe_unipU]
  fin_cases i <;> fin_cases j <;> simp

end CFSG.ComponentClassification.RankTwoL3Even
