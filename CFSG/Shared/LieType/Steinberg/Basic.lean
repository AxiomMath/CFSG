module

public import CFSG.LieType.Steinberg.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.Fact1019
open CFSG.LieType.Steinberg

public theorem ht_add_smul {r : ℕ} (a c : ℕ) (x y : Fin r → ℤ) :
    ht (a • x + c • y) = a * ht x + c * ht y := by
  simp [ht, Finset.sum_add_distrib, Finset.mul_sum]

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.Fact1019
