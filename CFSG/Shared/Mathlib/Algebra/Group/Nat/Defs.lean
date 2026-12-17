module

public import CFSG.Certificates.Kernel.Lie.CT.Core
public import Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.KC.U6.CountPf
open CFSG.KLie.CT

public theorem maskN_eq (w : Nat) : maskN w = 2 ^ w - 1 := by
  change (1 <<< w) - 1 = 2 ^ w - 1
  rw [Nat.shiftLeft_eq, Nat.one_mul]

end CFSG.KC.U6.CountPf

namespace CFSG.KC.U6.Snd
open CFSG.KLie.CT

public theorem fget_eq (X i w : ℕ) : fget X i w = X >>> (i * w) % 2 ^ w := by
  change (X >>> (i * w)) &&& (1 <<< w - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

end CFSG.KC.U6.Snd

namespace CFSG.KC.GMS.S17
open CFSG.KLie.CT

public theorem testBit_fget (X i w j : Nat) :
    (fget X i w).testBit j = (decide (j < w) && X.testBit (i * w + j)) := by
  have h1 : maskN w = 2 ^ w - 1 := by simp [maskN, pw2, Nat.shiftLeft_eq]
  change ((X >>> (i * w)) &&& maskN w).testBit j = _
  rw [h1, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.and_comm]

end CFSG.KC.GMS.S17

namespace CFSG.KC.S23

public theorem shl_lt {F w s b : ℕ} (hF : F < 2 ^ w) (hb : s + w ≤ b) : F <<< s < 2 ^ b := by
  rw [Nat.shiftLeft_eq]
  calc F * 2 ^ s < 2 ^ w * 2 ^ s := Nat.mul_lt_mul_of_pos_right hF (Nat.two_pow_pos s)
    _ = 2 ^ (s + w) := by rw [← Nat.pow_add, Nat.add_comm]
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb

end CFSG.KC.S23
