module

public import CFSG.GH74.E2.Shapes
import CFSG.LocalAnalysis.ComponentInitial.SmallLinearIsomorphisms

namespace CFSG.GH74.E2
open Blueprint

public theorem lieModel_of_shapeL27 {K : Type} [Group K] (h : ShapeL27 K) : LieModel K .PSL 2 7 1 := by
  rcases h with h | h
  · exact h
  · exact CFSG.LocalAnalysis.ComponentInitial.PSL3_two_PSL2_seven_paired_isomorphism K h

end CFSG.GH74.E2
