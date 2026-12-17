module

public import Certificates.Data.Kernel.Misc.Oq
import Mathlib.Data.Nat.Basic

namespace CFSG.KC.Misc.Oq

public theorem bit_eq (v j : ℕ) : bit v j = if v.testBit j then 1 else 0 := by
  have h : (v >>> j) &&& 1 = (v >>> j) % 2 := Nat.and_one_is_mod _
  have h2 : 1 &&& (v >>> j) = (v >>> j) % 2 := by rw [Nat.and_comm]; exact h
  show (v >>> j) &&& 1 = if (1 &&& v >>> j != 0) = true then 1 else 0
  rw [h, h2]
  rcases Nat.mod_two_eq_zero_or_one (v >>> j) with h0 | h0 <;> simp [h0]

end CFSG.KC.Misc.Oq
