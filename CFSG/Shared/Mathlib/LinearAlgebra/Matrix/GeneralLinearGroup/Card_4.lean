module

public import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Positivity.Finset

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6E

public theorem zpow_cases {G : Type*} [Group G] (u : G) (hu : u ^ 3 = 1) (k : ℤ) :
    u ^ k = 1 ∨ u ^ k = u ∨ u ^ k = u ^ 2 := by
  have h3 : u ^ (3 : ℤ) = 1 := by exact_mod_cast hu
  have hk : u ^ k = u ^ (k % 3) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod k 3, _root_.zpow_add, _root_.zpow_mul, h3, _root_.one_zpow, one_mul]
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
  · left; rw [hk, h]; simp
  · right; left; rw [hk, h]; simp
  · right; right; rw [hk, h]; simp [zpow_ofNat]

end CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6E
