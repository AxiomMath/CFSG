module

public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Ring.Nat

namespace CFSG.EvenSporadicStandard.ThStd

public theorem two_pow_mod_fifteen (v : ℕ) : 2 ^ v % 15 = 1 ∨ 2 ^ v % 15 = 2 ∨ 2 ^ v % 15 = 4 ∨
    2 ^ v % 15 = 8 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h | h <;> simp [h]

end CFSG.EvenSporadicStandard.ThStd

namespace CFSG

public theorem two_mul_xor (a b : ℕ) : 2 * (a ^^^ b) = 2 * a ^^^ 2 * b := by
  have h := Nat.shiftLeft_xor_distrib (i := 1) (a := a) (b := b)
  simp only [Nat.shiftLeft_eq, pow_one] at h
  rw [mul_comm 2 (a ^^^ b), h, mul_comm a 2, mul_comm b 2]

end CFSG
