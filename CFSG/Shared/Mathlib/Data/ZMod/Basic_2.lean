module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

namespace CFSG

public theorem two_pow_one (n : ℕ) : (2 : ZMod (2 ^ n - 1)) ^ n = 1 := by
  have h : ((2 ^ n - 1 + 1 : ℕ) : ZMod (2 ^ n - 1)) = 1 := by
    rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at h
  exact_mod_cast h

end CFSG

namespace CFSG.EvenSporadicStandard.HNRecog.Harada
variable {P : Type*} [Group P]

public theorem pow_mod_two {x : P} (hx : x * x = 1) (n : ℕ) : x ^ (n % 2) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, pow_two, hx, one_pow, mul_one]

end CFSG.EvenSporadicStandard.HNRecog.Harada

namespace CFSG
open scoped BigOperators
variable {m : ℕ}

public theorem twNat_eq {j j' : ℕ} (hj : j < m) (hj' : j' < m)
    (h : (j : ZMod m) = (j' : ZMod m)) : j = j' := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h

end CFSG

namespace CFSG.LieType.SeitzGeneration

public theorem dvd_pow_sub_one_iff_orderOf {p q e d : ℕ} (hq : 1 ≤ q) (he : orderOf (q : ZMod p) = e) :
    p ∣ q ^ d - 1 ↔ e ∣ d := by
  rw [← he, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub (Nat.one_le_pow _ _ hq), sub_eq_zero]
  simp

end CFSG.LieType.SeitzGeneration
