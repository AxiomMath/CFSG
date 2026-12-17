module

public import CFSG.Certificates.Kernel.Misc.GL52Ech
public import CFSG.Certificates.Kernel.Misc.GL52MatCode
import CFSG.Certificates.Kernel.Misc.GL52MatProved

namespace CFSG.KC.L52I
open CFSG.KC.Misc.GLM
open CFSG.KC.Misc.GLM.Ech
open CFSG.KC.Misc.GLM.Pf

public theorem bvo_row' (A : Mat) (i : Fin 5) : bvo 5 0 (rowK (mcode A) i) = A i := by
  funext j
  change (if (rowK (mcode A) i).testBit (j + 0) then (1 : ZMod 2) else 0) = A i j
  rw [Nat.add_zero, rowK_bit, decide_eq_true j.isLt, Bool.true_and, mcode_bit]
  generalize A i j = x
  revert x
  decide

end CFSG.KC.L52I
