module

public import Certificates.Data.Kernel.Misc.Hyp
import CFSG.Certificates.Kernel.Spor.PK.Basic
import CFSG.Certificates.Kernel.Spor.PK.MiscBase
import Mathlib.Algebra.Order.Ring.Nat

namespace CFSG.KC.Misc.Hyp
open CFSG.KC.Misc.Lines
open CFSG.KS.PK
open CFSG.KC.Ord
open CFSG.KC.Misc
open CFSG.KC.Misc.O73
set_option exponentiation.threshold 10000

public theorem wordsK_step_zero_left (TP : Nat → Nat) (QB PW h k acc : Nat) (h0 : acc = 0) :
    wordsK.step TP QB PW h k acc = 0 := by
  unfold wordsK.step
  simp [letN_eq, h0]

end CFSG.KC.Misc.Hyp
