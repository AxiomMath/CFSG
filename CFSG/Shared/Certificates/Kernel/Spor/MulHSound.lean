module

public import CFSG.Certificates.Kernel.Spor.MulHSound
public import CFSG.LocalAnalysis.ComponentClassification.J2CoverAutNative

namespace CertificateChecks.KernelSeitz77.J2U0K
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.MulH
open CFSG.Sporadic.Th.Native
open CFSG.ComponentClassification.J2Cover
set_option maxRecDepth 400000

public theorem arrTable_unpack (X : Nat) : arrTable 315 (unpack 315 9 X) = tabT (unpack 315 9 X) := by
  apply Array.ext (by simp [arrTable, tabT, unpack])
  intro i h1 h2
  simp [arrTable, tabT, unpack]

end CertificateChecks.KernelSeitz77.J2U0K

namespace CertificateChecks.KernelD42Tri
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.MulH
open CFSG.Sporadic.Th.Native
set_option maxRecDepth 400000

public theorem arrTable_unpack (X : Nat) :
    CFSG.ComponentClassification.J2Cover.arrTable 360 (unpack 360 9 X) = tabT (unpack 360 9 X) := by
  apply Array.ext (by simp [CFSG.ComponentClassification.J2Cover.arrTable, tabT, unpack])
  intro i h1 h2
  simp [CFSG.ComponentClassification.J2Cover.arrTable, tabT, unpack]

end CertificateChecks.KernelD42Tri
