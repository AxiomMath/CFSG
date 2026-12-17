module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import CFSG.Mathlib.Algebra.Divisibility.Finite

namespace CFSG.Quasithin.A94.He42SE

public theorem he42s2_eq_of_sq_eq_one_quaternion {n : ℕ} [NeZero n] {x y : QuaternionGroup n}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) : x = y := by
  have han : (QuaternionGroup.a (n : ZMod (2 * n)) : QuaternionGroup n) ≠ 1 := by
    rw [← QuaternionGroup.a_one_pow]
    refine pow_ne_one_of_lt_orderOf (NeZero.ne n) ?_
    rw [QuaternionGroup.orderOf_a_one]
    have := NeZero.pos n
    omega
  have hmem : ∀ g : QuaternionGroup n, g ^ 2 = 1 → g ∈ Subgroup.zpowers (QuaternionGroup.a 1) := by
    intro g hg
    rcases g with i | i
    · refine Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℤ), ?_⟩
      rw [zpow_natCast, QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]
    · rw [QuaternionGroup.xa_sq] at hg
      exact absurd hg han
  have := eq_of_sq_eq_one_of_isCyclic (C := Subgroup.zpowers (QuaternionGroup.a (1 : ZMod (2 * n))))
    (x := ⟨x, hmem x hx⟩) (y := ⟨y, hmem y hy⟩) (Subtype.ext (by simpa using hx))
    (Subtype.ext (by simpa using hy)) (fun h => hx1 (congrArg Subtype.val h))
    (fun h => hy1 (congrArg Subtype.val h))
  exact congrArg Subtype.val this

end CFSG.Quasithin.A94.He42SE
