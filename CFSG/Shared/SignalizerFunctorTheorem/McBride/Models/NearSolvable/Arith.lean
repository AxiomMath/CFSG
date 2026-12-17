module

public import Mathlib.Algebra.Group.Nat.Defs
import CFSG.SignalizerFunctorTheorem.McBride.Models.NearSolvable.Arith

namespace CFSG.SignalizerFunctorTheorem.McBride.NearSolvable

public theorem three_pow_dvd_psl2_three (p : ℕ) : 3 ^ p ∣ 3 ^ p * ((3 ^ p) ^ 2 - 1) / 2 := by
  rw [Nat.mul_div_assoc _ (two_dvd_three_pow_sq_sub_one p)]
  exact dvd_mul_right _ _

end CFSG.SignalizerFunctorTheorem.McBride.NearSolvable
