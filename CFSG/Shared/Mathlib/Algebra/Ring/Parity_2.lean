module

public import Mathlib.Algebra.Ring.Parity
import CFSG.Mathlib.Algebra.Ring.Parity

namespace CFSG.Semidihedral.FixedFieldData

public theorem odd_power_mod_eight {q0 d : ℕ} (hodd : Odd q0) (hd : Odd d) :
    q0 ^ d % 8 = q0 % 8 := by
  obtain ⟨m, rfl⟩ := hd
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, sq_mod_eight_of_odd hodd, one_pow]
  simp

end CFSG.Semidihedral.FixedFieldData
