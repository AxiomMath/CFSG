module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.CharP.Two

namespace CFSG.RankThree.GF2n.Tim79
variable {K : Type*} [Field K] [CharP K 2] {E : Type*} [AddCommGroup E] [Module K E] (B : LinearMap.BilinForm K E)

public theorem bilin_symm (hBalt : ∀ x, B x x = 0) (x y : E) : B x y = B y x := by
  have h := hBalt (x + y)
  simp only [map_add, LinearMap.add_apply, hBalt, zero_add, add_zero] at h
  exact (CharTwo.add_eq_zero.mp h).symm

end CFSG.RankThree.GF2n.Tim79
