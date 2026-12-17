module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum.Pow

namespace CFSG.KC.FzUT

public theorem and15 (x : Nat) : x &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 4
  norm_num at this
  exact this

end CFSG.KC.FzUT

namespace CFSG.ClassicalInvolution.PhanDn.D4Q2

public theorem xor_lt {u v : ℕ} (hu : u < 65536) (hv : v < 65536) : u ^^^ v < 65536 := by
  rw [show (65536 : ℕ) = 2 ^ 16 by norm_num] at hu hv ⊢
  exact Nat.xor_lt_two_pow hu hv

end CFSG.ClassicalInvolution.PhanDn.D4Q2

namespace CFSG

public theorem odd_of_two_pow_mod_three {n : ℕ} (h : 2 ^ n % 3 = 2) : Odd n := by
  by_contra hn
  obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hn
  rw [← two_mul, pow_mul, Nat.pow_mod] at h
  norm_num at h

end CFSG
