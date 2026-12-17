module

public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic

namespace CFSG.KS.ONPw

public theorem land_lt (x m : Nat) : Nat.land x (Nat.sub (Nat.shiftLeft 1 m) 1) < 2 ^ m := by
  have s : Nat.shiftLeft 1 m = 2 ^ m := (Nat.shiftLeft_eq 1 m).trans (Nat.one_mul _)
  rw [s]
  exact (Nat.and_two_pow_sub_one_eq_mod x m).trans_lt (Nat.mod_lt _ (Nat.two_pow_pos m))

end CFSG.KS.ONPw

namespace CFSG.Semidihedral.AllPrime.SL2Sections

public theorem mul_sq_sub_one_lt {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) :
    x * (x ^ 2 - 1) < y * (y ^ 2 - 1) := by
  have hy : 2 ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h1 : x * (x ^ 2 - 1) ≤ x * (y ^ 2 - 1) :=
    Nat.mul_le_mul_left x (Nat.sub_le_sub_right (Nat.pow_le_pow_left hxy.le 2) 1)
  have h2 : x * (y ^ 2 - 1) < y * (y ^ 2 - 1) := Nat.mul_lt_mul_of_pos_right hxy (by omega)
  exact h1.trans_lt h2

end CFSG.Semidihedral.AllPrime.SL2Sections
