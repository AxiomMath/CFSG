module

public import CFSG.Quasithin.Vol2.Ch12Sec7ModData2
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Data.Bool.Basic
import Mathlib.Data.LawfulXor.Basic

namespace CFSG.KS.C7214
open CFSG.Quasithin.H13.S127.Mod

public theorem bitV_xor (a b i x : ℕ) : bitV (a ^^^ b) i x = bitV a i x ^^^ bitV b i x := by
  unfold bitV
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp

end CFSG.KS.C7214
