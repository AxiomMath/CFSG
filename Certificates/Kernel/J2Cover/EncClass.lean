module

public import Certificates.Kernel.J2Cover.K21T
public import CFSG.Certificates.Kernel.J2CoverSound
import CFSG.Certificates.Kernel.Common.Harness
import Mathlib.Tactic.IntervalCases

public section

set_option maxRecDepth 400000

namespace CertificateChecks.KernelJ2Cover

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KC.Child3 CFSG.KC.J2Cover
open CFSG.KC.Misc.ArrEnum CFSG.KC.DecText TxtKernel
open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.Sporadic.Th.Native
open CFSG.Sporadic.Schreier.Native CFSG.ComponentClassification.J2Cover
open CFSG.ComponentClassification.J2Cover.Kernel

theorem facts10021E : cpACheck = true ∧ crACheck = true ∧ cpTCheck = true ∧ crTCheck = true ∧
    crUCheck = true :=
  ⟨CertificateChecks.KernelJ2Cover.cpA, CertificateChecks.KernelJ2Cover.crA, CertificateChecks.KernelJ2Cover.cpT, CertificateChecks.KernelJ2Cover.crT, CertificateChecks.KernelJ2Cover.crU⟩

end CertificateChecks.KernelJ2Cover

end
