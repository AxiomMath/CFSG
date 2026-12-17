module

public import Certificates.Kernel.Sporadic.RawGenSl
public import Certificates.Kernel.SporSch.Ru.Lines
public import Certificates.Kernel.SporSch.Ru.JCPLv0
public import Certificates.Kernel.SporSch.Ru.JCPLv1
public import Certificates.Kernel.SporSch.Ru.JCPLv2
public import Certificates.Kernel.SporSch.Ru.JCPLv3
public import CFSG.Sporadic.Schreier.RuCheckChainsInputs
import CFSG.Certificates.Kernel.Common.Harness

public section

set_option maxRecDepth 400000

#ks_rawchain_sl2_join CertificateChecks.KernelSporSch.RuJS

end

namespace CertificateChecks.KernelSporSch.RuEnd
open CFSG.KC.Enum
open CertificateChecks.KernelSporSch
set_option maxRecDepth 400000

public theorem _root_.CertificateChecks.KernelSporSch.RuJ.sOKJ : allN 18 (fun j => Nat.beq (RuJS.S j) (RuT4060.L (Nat.add 15 j))) = true := by
  quickRfl

end CertificateChecks.KernelSporSch.RuEnd
