module

public import CFSG.Sporadic.Co2Smith.S0Enum

public section

namespace CFSG.Sporadic.Co2Smith

open CFSG.Sporadic.Co2Cert CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix
open scoped Matrix

attribute [local irreducible] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

@[expose, irreducible] def cT : Array (Array (Array ℕ)) := Native.tArrN seedRowsArr

theorem cT_eq : cT = Native.tArrN seedRowsArr := by unfold cT; rfl

theorem sElt_val'
    (n : ℕ) : (sElt n).val.val = rowsMatrix 22 (Native.sRowsN cT n) := by
  rw [cT_eq]
  exact sElt_val n

end CFSG.Sporadic.Co2Smith
