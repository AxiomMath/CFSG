module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

namespace CFSG.SeitzReduction.RankOne
variable {E : Type*} [Field E] [CharP E 2] (σ : E →+* E)

omit [CharP E 2] in
public theorem norm_add_eq (a b : E) :
    (a + b) * σ (a + b) = a * σ a + b * σ b + (a * σ b + σ a * b) := by
  rw [map_add]
  ring

end CFSG.SeitzReduction.RankOne
