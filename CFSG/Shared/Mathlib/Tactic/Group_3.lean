module

public import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Group

namespace CFSG.GH74.GLS.Stage4.Rest.F1Loc
variable {Q : Type*} [Group Q] {c : Q}

public theorem zpow_mod_three (hc3 : c ^ 3 = 1) (n : ℤ) : c ^ n = c ^ (n % 3) := by
  conv_lhs => rw [← Int.emod_add_mul_ediv n 3]
  have h3 : c ^ (3 : ℤ) = 1 := by exact_mod_cast hc3
  rw [zpow_add, zpow_mul, h3, one_zpow, mul_one]

end CFSG.GH74.GLS.Stage4.Rest.F1Loc
