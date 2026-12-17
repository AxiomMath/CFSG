module

public import CFSG.GH74.E2.Shapes
import CFSG.LocalAnalysis.ComponentInitial.OddLinearTwoAliases

namespace CFSG.GH74.AS16.E2
open Subgroup
open CFSG
open CFSG.Blueprint
open CFSG.GH74.E2 hiding Hyp

public theorem lieModel_of_shapeA5
    {K : Type} [Group K] (h : ShapeA5 K) : LieModel K .PSL 2 5 1 := by
  rcases h with h | h | h
  · exact Or.inl ⟨by decide,
      CFSG.LocalAnalysis.ComponentInitial.statedClassicalModel_psl_two_five_of_alternating_five K h⟩
  · exact Or.inl ⟨by decide,
      CFSG.LocalAnalysis.ComponentInitial.statedClassicalModel_psl_two_five_of_alternating_five K
        (CFSG.LocalAnalysis.ComponentInitial.PSL2_four_alternating_five_model K h)⟩
  · exact h

end CFSG.GH74.AS16.E2
