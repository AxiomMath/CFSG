module

public import CFSG.FeitThompson.Definitions.WeightedSubcoherenceBlockData
public import CFSG.FeitThompson.Representations.ClassFunctionInnerProductNorms

namespace CFSG.FeitThompson.CoherentAntirealBlock

public theorem charInner_eq_cfInner {X : Type*} [Fintype X] (f h : X → ℂ) :
    charInner f h = cfInner f h := by
  rw [charInner_def, cfInner_def, Nat.card_eq_fintype_card]

end CFSG.FeitThompson.CoherentAntirealBlock
