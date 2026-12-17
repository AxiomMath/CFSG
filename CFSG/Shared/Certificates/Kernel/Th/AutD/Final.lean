module

public import Certificates.Data.Th687.AutD
import Certificates.Kernel.Th.AutD.Final

namespace CertificateChecks.KernelTh.AutD
open CFSG.Sporadic.Th.Recog
open CFSG.PSL3Four.Native
set_option maxRecDepth 100000

public theorem autD_true : piCheck () = true ∧ iotaCheck () = true ∧ partnerCheck () = true ∧
    hGenCheck () = true ∧ invsOK 51 (dEnum ()).tabs (dEnumInv ()) = true ∧
    cover24Check () = true ∧ autCheck () = true :=
  ⟨pi_ok, iota_ok, part_ok, hgen_ok, invs_ok, cover_ok, aut_ok⟩

end CertificateChecks.KernelTh.AutD
