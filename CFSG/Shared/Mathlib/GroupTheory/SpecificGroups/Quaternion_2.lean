module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerpV3.WF
open QuaternionGroup

public theorem q8_central : ∀ q : QuaternionGroup 2, (∀ g : QuaternionGroup 2, q * g = g * q) →
    q = 1 ∨ q = a 2 := by
  decide +kernel

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerpV3.WF

namespace CFSG.RankThree.PartTwo.Sec18.Item187Proof

public theorem q8_sq : ∀ u : QuaternionGroup 2, u * u = 1 ∨ u * u = QuaternionGroup.a 2 := by
  decide

end CFSG.RankThree.PartTwo.Sec18.Item187Proof

namespace CFSG

public theorem quaternion_two_a_comm :
    ∀ x : QuaternionGroup 2, QuaternionGroup.a 2 * x = x * QuaternionGroup.a 2 := by
  decide

end CFSG

namespace CFSG.GH74.E2

public theorem q8_sq : ∀ x : QuaternionGroup 2, x ≠ 1 → x ≠ QuaternionGroup.a 2 →
    x * x = QuaternionGroup.a 2 := by decide

end CFSG.GH74.E2

namespace CFSG

public theorem inv_a {n : ℕ} (i : ZMod (2 * n)) :
    (QuaternionGroup.a i : QuaternionGroup n)⁻¹ = QuaternionGroup.a (-i) :=
  inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a, add_neg_cancel,
    QuaternionGroup.a_zero])

end CFSG

namespace CFSG.OddTranspositions.PartThree.Wong.RootData

public theorem q8_a_one_sq : (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 2 =
    QuaternionGroup.a 2 := by
  decide +kernel

end CFSG.OddTranspositions.PartThree.Wong.RootData

namespace CFSG

open QuaternionGroup in
public theorem inv_xa {n : ℕ} (i : ZMod (2 * n)) :
    (xa i : QuaternionGroup n)⁻¹ = xa ((n : ZMod (2 * n)) + i) := rfl

end CFSG
