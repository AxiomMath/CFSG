module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.CharP.Reduced

namespace CFSG.Timmesfeld.Transvection.RelBuild
variable {F : Type*} [Field F] [CharP F 2]

public theorem exists_sq_eq [Finite F] (x : F) : ∃ s, s ^ 2 = x := by
  obtain ⟨s, hs⟩ := isSquare_of_charTwo' x
  exact ⟨s, by rw [hs, sq]⟩

end CFSG.Timmesfeld.Transvection.RelBuild
