module

public import Certificates.Data.ONanF2Tools
import Mathlib.Algebra.Order.Ring.Star

namespace CFSG.OddStandard.ONanRec.Model
open F2
open F2.AlpE

public theorem invEL_getD (i : Fin 7) : invEL.getD i 1 = invE i := by
  fin_cases i <;> simp [invEL]

end CFSG.OddStandard.ONanRec.Model
