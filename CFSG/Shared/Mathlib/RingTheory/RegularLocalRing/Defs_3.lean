module

public import CFSG.LinearAlgebra.FixedPointFreeOrderThreeField
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.LocalAnalysis.GorensteinLyons.OrderThreeHermitian
open CFSG.LinearAlgebra

public theorem omega_ne_one : omega ≠ 1 := by
  intro h
  have h2 := omega_sq
  rw [h, one_pow, one_add_one_eq_two, omegaField_two_eq_zero] at h2
  exact one_ne_zero h2

end CFSG.LocalAnalysis.GorensteinLyons.OrderThreeHermitian

namespace CFSG.LocalAnalysis.GorensteinLyons.OrderThreeHermitian
open CFSG.LinearAlgebra

public theorem omega_ne_zero : omega ≠ 0 := by
  intro h
  have h2 := omega_sq
  rw [h, zero_pow two_ne_zero, zero_add] at h2
  exact zero_ne_one h2

end CFSG.LocalAnalysis.GorensteinLyons.OrderThreeHermitian

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
open CFSG.LinearAlgebra

public theorem k328r4c_omega_order : orderOf (omega : OmegaField) = 3 := by
  have hω3 : (omega : OmegaField) ^ 3 = 1 := by
    linear_combination (omega + 1) * omega_sq + omega * omegaField_two_eq_zero
  have hω1 : (omega : OmegaField) ≠ 1 := fun h => by
    have := omega_sq
    rw [h] at this
    exact one_ne_zero (by linear_combination (-1 : OmegaField) * this)
  exact orderOf_eq_prime hω3 hω1

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
