module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import CFSG.Mathlib.Tactic.NormNum.BigOperators
import CFSG.Shared.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

public section

namespace CFSG.ClassicalInvolution.ModelFacts.MF15

variable {F : Type} [Field F] [Finite F]

theorem isSquare_neg_of_not {s : F} (hs : ¬ IsSquare s)
    (h1 : ¬ IsSquare (-1 : F)) : IsSquare (-s) := by
  have := isSquare_mul_of_not_isSquare h1 hs
  simpa using this

end CFSG.ClassicalInvolution.ModelFacts.MF15
