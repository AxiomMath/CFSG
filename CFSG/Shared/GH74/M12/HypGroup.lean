module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CFSG.GH74.M12.HypGroup
import CFSG.Mathlib.FieldTheory.Finite.Basic

namespace CFSG.Quasithin.H13.GL4
open Matrix
open CFSG
open CFSG.GH74.M12.Hyp

public theorem nonempty_gl2_mulEquiv_perm3 : Nonempty (GL (Fin 2) (ZMod 2) ≃* Equiv.Perm (Fin 3)) := by
  let ua : GL (Fin 2) (ZMod 2) := ⟨!![1, 1; 0, 1], !![1, 1; 0, 1], by decide, by decide⟩
  let ub : GL (Fin 2) (ZMod 2) := ⟨!![1, 0; 1, 1], !![1, 0; 1, 1], by decide, by decide⟩
  have hab : ua * ub ≠ ub * ua := fun h => absurd (congrArg Units.val h) (by decide)
  exact nonempty_mulEquiv_perm_three_of_card_six natCard_GL_two ua ub hab

end CFSG.Quasithin.H13.GL4
