module

public import CFSG.Certificates.Kernel.Spor.RawDefs
public import CFSG.Monster.B.Mathieu.Order
import Certificates.Kernel.HS100.Five
import Certificates.Kernel.LocalComp.ExcGlue

namespace CertificateChecks.KernelHS100
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.Monster.B.Mathieu
set_option maxRecDepth 400000

public theorem kdId : imageList (1 : Equiv.Perm (Fin 100)) = (unpack 100 7 (pidn 100 7)).toList :=
  CertificateChecks.KernelLC.ExcGlue.one_img (CFSG.KC.BfsPin.idK_of_szOK hw)

end CertificateChecks.KernelHS100
