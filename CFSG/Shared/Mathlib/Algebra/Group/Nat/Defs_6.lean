module

public import Certificates.Data.Kernel.Misc.GL52Mat
import Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.KC.Misc.GLM.Pf

public theorem bitK_eq (x i : Nat) : bitK x i = x.testBit i := by
  have e : Nat.land (Nat.shiftRight x i) 1 = x / 2 ^ i % 2 := by
    change (x >>> i) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  unfold bitK
  change Nat.beq (Nat.land (Nat.shiftRight x i) 1) 1 = _
  rw [e, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> rw [h] <;> rfl

end CFSG.KC.Misc.GLM.Pf
