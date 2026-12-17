module

public import CFSG.LocalAnalysis.ComponentClassification.J2CoverAutCheckInputs
public import CFSG.RankThree.Native.PermEnumeration
public import CFSG.RankThree.PartTwo.Sec4.Sporadic.J2Data45
import Certificates.Kernel.Misc.Perm.J2Fam

namespace CertificateChecks.KernelMisc.J2Cent
open CFSG.ComponentClassification.J2Cover
open CFSG.RankThree.PartTwo.Sec4.Sporadic.J2
open CFSG.RankThree.Native
open CertificateChecks.KernelMisc.J2Fam
set_option maxRecDepth 400000

public theorem gensCv_spec :
    ∀ k < gensCvArr.size, validA 315 gensCvArr[k]! = true ∧ inP gensCvArr[k]! = true :=
  fun k hk => okA_spec (okgv k (gv_size ▸ hk))

end CertificateChecks.KernelMisc.J2Cent
