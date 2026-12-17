module

public import Certificates.Kernel.Sporadic.OddCore.Suz10740
public import Certificates.Kernel.Sporadic.OddCore.Suz26990F
import CFSG.Certificates.Kernel.Common.Harness

public section

set_option maxRecDepth 400000

namespace CertificateChecks.KernelSpor.S26990

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KS.PEnum CFSG.KC.L34KSnd
open CertificateChecks.KernelSpor.OddCore CFSG.EvenSporadicStandard.Solomon78
open CFSG.EvenSporadicStandard.Induction
open CFSG.Monster.B.Co2.Native CFSG.Sporadic.SuzOddCore CFSG.PSL3Four.Native
open CFSG.Certificates.Native
open CFSG.KLie.CT (andB orB notB)

theorem lettersN : lettersOK 2 suzWordN = true ∧ lettersOK 2 suzWordD = true := by
  constructor <;> decide +kernel

end CertificateChecks.KernelSpor.S26990

end
