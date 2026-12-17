module

public import Certificates.Kernel.Misc.Tits.Pi7092
import CFSG.Certificates.Kernel.Misc.TitsPiSound

namespace CertificateChecks.KernelMisc.TitsJ47
open CFSG.KS
open CFSG.KS.Raw
open CertificateChecks.KernelMisc
set_option maxRecDepth 400000

public theorem pi_eq : CFSG.Quasithin.titsPiArr = unpack 1755 11 TitsPi.P :=
  CFSG.KC.TitsPi.cmpL_sound TitsPi.bind

end CertificateChecks.KernelMisc.TitsJ47
