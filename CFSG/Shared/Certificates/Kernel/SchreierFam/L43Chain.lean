module

public import Certificates.Kernel.SchreierFam.L43Chain
import CFSG.Certificates.Kernel.Misc.ArrBind

namespace CertificateChecks.Batch22240
open CFSG.ComponentClassification.HarrisLit.P1
open CFSG.ComponentClassification.HarrisLit.P1.L43
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.Misc.ArrEnum
open CertificateChecks.KernelSchreierFam

public theorem binds : Binds 80 7 L43.S 11 6 L43.BP chainS baseArr :=
  ⟨by norm_num, by norm_num, by norm_num, by decide +kernel,
    fun j hj => arrBind_sound (L43.bS j hj), by decide +kernel, L43.bget⟩

end CertificateChecks.Batch22240
