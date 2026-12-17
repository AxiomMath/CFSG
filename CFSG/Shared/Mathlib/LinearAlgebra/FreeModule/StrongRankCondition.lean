module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

namespace CFSG.LargeExtraspecial.OrthoF2
open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

public theorem finrank_span_pair {x y : V} (h : LinearIndependent (ZMod 2) ![x, y]) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) {x, y}) = 2 := by
  have := finrank_span_eq_card h
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at this

end CFSG.LargeExtraspecial.OrthoF2
