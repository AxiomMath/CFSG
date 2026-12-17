module

public import CFSG.Certificates.Kernel.LocalQT.RunF3Sound
public import Certificates.Kernel.TcGen.Fi23

namespace CertificateChecks.KernelAM.Fi23
open CertificateChecks.KernelTc.Fi23
open CFSG.KC.OpsLayF3
set_option maxRecDepth 400000
set_option Elab.async false

public theorem f3good : Good lay 16 := ⟨lay_ok, rfl, by decide, by decide⟩

end CertificateChecks.KernelAM.Fi23
