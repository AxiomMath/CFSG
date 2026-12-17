module

public import CFSG.RankThree.PartTwo.Sec21.RudvalisFF81Sp4CenDefs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

namespace CFSG.RankThree.PartTwo.Sec21.FF81.Sp4Cen

public theorem card_GL4 : Nat.card GL4 = 20160 := by
  rw [Matrix.card_GL_field, ZMod.card]
  simp [Fin.prod_univ_succ]

end CFSG.RankThree.PartTwo.Sec21.FF81.Sp4Cen
