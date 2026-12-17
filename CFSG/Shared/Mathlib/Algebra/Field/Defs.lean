module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Notation.Pi.Basic

namespace CFSG.RankThree.PartOne.KCMatrixAlgebra
variable {ι : Type*} [DecidableEq ι] {K : ι → Type*} [∀ i, Field (K i)]

public theorem apply_ne_zero_of_mul_single_one_eq {g : ∀ i, K i} {i : ι}
    (hg : g * Pi.single i 1 = g) (hg0 : g ≠ 0) : g i ≠ 0 := by
  intro hi
  apply hg0
  funext l
  by_cases hl : l = i
  · subst hl; exact hi
  · have := congrFun hg l
    simpa [Pi.single_eq_of_ne hl] using this.symm

end CFSG.RankThree.PartOne.KCMatrixAlgebra

namespace CFSG.RankThree.PartOne.KCMatrixAlgebra
variable {ι : Type*} [DecidableEq ι] {K : ι → Type*} [∀ i, Field (K i)]

public theorem single_one_mul_eq_single_one {f : ∀ i, K i} {j : ι} (hj : f j = 1) :
    (Pi.single j 1 : ∀ i, K i) * f = Pi.single j 1 := by
  funext l
  by_cases hl : l = j
  · subst hl; simp [hj]
  · simp [Pi.single_eq_of_ne hl]

end CFSG.RankThree.PartOne.KCMatrixAlgebra
