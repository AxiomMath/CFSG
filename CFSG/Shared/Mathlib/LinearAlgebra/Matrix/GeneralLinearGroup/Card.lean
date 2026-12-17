module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

namespace CFSG.HardMathSupport.GuralnickMalle

public theorem card_GL_three (K : Type) [Field K] [Finite K] :
    Nat.card (GL (Fin 3) K) =
      (Nat.card K ^ 3 - 1) * (Nat.card K ^ 3 - Nat.card K) *
        (Nat.card K ^ 3 - Nat.card K ^ 2) := by
  let : Fintype K := Fintype.ofFinite K
  have h := Matrix.card_GL_field (𝔽 := K) (n := 3)
  rw [Fin.prod_univ_three] at h
  rw [← Nat.card_eq_fintype_card] at h
  simpa using h

end CFSG.HardMathSupport.GuralnickMalle
