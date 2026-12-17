module

public import Mathlib.Algebra.Group.Defs

namespace CFSG

public theorem mul_mul_comm_of_commute {G : Type*} [Group G] {x y z w : G} (h : z * y = y * z) :
    x * z * (y * w) = x * y * (z * w) := by
  calc x * z * (y * w) = x * (z * y) * w := by simp only [mul_assoc]
    _ = x * (y * z) * w := by rw [h]
    _ = x * y * (z * w) := by simp only [mul_assoc]

end CFSG
