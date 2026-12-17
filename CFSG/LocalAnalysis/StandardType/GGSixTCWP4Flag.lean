module

public import CFSG.Assembly.GL83LieDefs
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.StandardType.TableCRes

open CFSG.Assembly (LargeEvenLabel LargeEvenLieTag LargeEvenSplit LargeEvenHalfSplit
  LargeEvenUntwisted)

theorem tc_three_dvd_two_pow_sub_one_iff {n : ℕ} (_hn : 1 ≤ n) : 3 ∣ 2 ^ n - 1 ↔ n % 2 = 0 := by
  have h := tc_two_pow_mod_three n
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  split_ifs at h <;> omega

end CFSG.StandardType.TableCRes

end

namespace CFSG.StandardType.TableCRes

public theorem w5T_two_pow_cast_three {f : ℕ} (hf : f % 2 = 1) :
    (((2 ^ f : ℕ)) : ZMod 3) = 2 := by
  have h := tc_two_pow_mod_three f
  rw [ite_eq_right (by omega)] at h
  rw [← ZMod.natCast_mod, h]
  rfl

end CFSG.StandardType.TableCRes
