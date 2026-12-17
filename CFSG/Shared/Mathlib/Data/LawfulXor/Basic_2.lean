module

public import CFSG.Quasithin.Vol2.Ch12Sec7ModData2
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.NeZero
import Mathlib.Data.LawfulXor.Basic

namespace CFSG.KS.C7214
open CFSG.Quasithin.H13.S127.Mod

public theorem app_zero (B : B6) : B.app 0 = 0 := by simp [B6.app, bitV]

end CFSG.KS.C7214
