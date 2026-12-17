module

public import CFSG.Certificates.Kernel.L34W.Tab42Sound
public import Certificates.Kernel.LocalComp.L34RData
import Certificates.Kernel.LocalComp.L34Cert

namespace CertificateChecks.KernelLC.L34Field
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.L34W
open CertificateChecks.KernelLC.L34Cert
open CFSG.PSL3Four.Native

public theorem gensG : GensG L34R.G := fun _ hj => ⟨g_eq hj, cnG hj⟩

end CertificateChecks.KernelLC.L34Field
