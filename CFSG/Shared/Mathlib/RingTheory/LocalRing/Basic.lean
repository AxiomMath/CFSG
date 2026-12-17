module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.RingTheory.LocalRing.Basic

namespace CFSG.RankThree.PartOne.KCMatrixAlgebra
variable {ι : Type*} [DecidableEq ι] {K : ι → Type*} [∀ i, Field (K i)]

public theorem single_one_ne_zero (i : ι) : (Pi.single i 1 : ∀ i, K i) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

end CFSG.RankThree.PartOne.KCMatrixAlgebra
