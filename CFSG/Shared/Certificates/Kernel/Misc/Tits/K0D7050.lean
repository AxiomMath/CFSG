module

public import Certificates.Kernel.Misc.Tits.K0D7050
import CFSG.Certificates.Kernel.Spor.RawSiftK

namespace CertificateChecks.KernelMisc.E7043
open CFSG
open CFSG.Quasithin
open CFSG.Quasithin.RuRank3
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CertificateChecks.KernelMisc
set_option maxRecDepth 400000

public theorem permsK :
    allN 5 (fun j => permOK 1755 11 (mask 11) (1755 * 11) (TitsK0.S j) (TitsK0.SI j)) = true :=
  (CFSG.KS.Raw.Orb.head_facts TitsK0.head).1

end CertificateChecks.KernelMisc.E7043
