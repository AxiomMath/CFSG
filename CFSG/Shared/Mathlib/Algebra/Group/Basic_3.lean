module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Ring.Defs

namespace CFSG.CGT.PushingUpLit.T2KR.Model613.Struct613Rel
variable {G : Type} [Group G]

public theorem inv_eq_self {x : G} (h : x * x = 1) : x⁻¹ = x := inv_eq_of_mul_eq_one_right h

end CFSG.CGT.PushingUpLit.T2KR.Model613.Struct613Rel

namespace CFSG.HardMathSupport.Timmesfeld.DFour
variable {A : Type*} [CommRing A] {c : A} (hc : 3 * c = 1)

omit hc in
public theorem cube_mul {g h : A} (hg : g ^ 3 = 1) (hh : h ^ 3 = 1) : (g * h) ^ 3 = 1 := by
  rw [mul_pow, hg, hh, one_mul]

end CFSG.HardMathSupport.Timmesfeld.DFour

namespace CFSG

public theorem comm_of_sq_eq_one {M : Type*} [Group M] {a b : M} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b * (a * b) = 1) : a * b = b * a := by
  have h1 : (a * b)⁻¹ = a * b := inv_eq_of_mul_eq_one_right hab
  rw [← h1, mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb]

end CFSG
