
module

public import Certificates.Kernel.Sporadic.ON5.Final
public import CFSG.Certificates.Kernel.Spor.ChainFKProof
import CFSG.Certificates.Kernel.Common.Harness
import Mathlib.Tactic.IntervalCases

public section

set_option maxRecDepth 400000

namespace CertificateChecks.KernelSpor.ON5K

open CFSG.KC.Enum CFSG.KS CFSG.KS.ON CFSG.KS.CB CFSG.KS.CH CFSG.KS.Raw CFSG.KS.Prim CFSG.KS.PEnum
open CFSG.KC.BfsPin CFSG.ONSchreier CFSG.ONSchreier.Native CFSG.PSL3Four.Native

theorem m120_strong_sizes :
    Data.M120Chain.strongGenerators.all (fun g => g.size == 120) = true := by
  rw [← Array.all_toList]
  quickRfl

end CertificateChecks.KernelSpor.ON5K

end
