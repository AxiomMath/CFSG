module

public import Certificates.Kernel.Sporadic.ON3.U
public import CFSG.Certificates.Kernel.Spor.ChainFKProof
import CFSG.Certificates.Kernel.Common.Harness
import Mathlib.Tactic.IntervalCases

public section

set_option maxRecDepth 400000

namespace CertificateChecks.KernelSpor.ON3

open CFSG.KC.Enum CFSG.KS CFSG.KS.CB CFSG.KS.CH CFSG.KS.PW CFSG.ONSchreier CFSG.ONSchreier.Native

theorem psl_sizes : Data.PSL120Chain.strongGenerators.size = 12 ∧
    Data.PSL120Chain.strongGenerators.all (fun g => g.size == 120) = true :=
  ⟨rfl, by rw [← Array.all_toList]; quickRfl⟩

end CertificateChecks.KernelSpor.ON3

end
