module

public import Certificates.Data.Kernel.KDense.Twins
import CFSG.Certificates.Kernel.KDense.SepSpread
import CFSG.Certificates.Kernel.Trace6091.TwinEq
import CFSG.Init.Data.Nat.Basic
import CFSG.Init.Prelude
import CFSG.Mathlib.Data.Bool.Basic
import CFSG.Monster.B.Rep4371.GlueDefs

namespace CFSG.KC.KDense.SepAux
open CFSG.KC
open CFSG.Monster.B.Rep4371

public theorem wordT_eqN (a : ℕ) : wordT a = Native.wordN a := by
  rw [CFSG.KC.Trace6091.wordT_eq, native_wordN]

end CFSG.KC.KDense.SepAux
