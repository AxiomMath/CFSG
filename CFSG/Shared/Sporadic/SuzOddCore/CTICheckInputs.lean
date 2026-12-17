module

public import CFSG.Sporadic.SuzOddCore.CTICheckInputs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Nat.Cast.Order.Ring

namespace CertificateChecks.KernelSpor.SuzD
open CFSG.Sporadic.SuzOddCore
open CFSG.PSL3Four.Native
set_option maxRecDepth 400000

public theorem kGens_size : (kGens 0).size = 22 := by
  simp [kGens, invInnerGenArrs, invInnerGenCounts]

end CertificateChecks.KernelSpor.SuzD
