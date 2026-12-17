module

public import Certificates.Data.Kernel.SporSch.MathieuOC
public import Certificates.Kernel.SporSch.Pair.McLCheck
import CFSG.Certificates.Kernel.Common.Harness
import CFSG.Certificates.Kernel.SporSch.McLSylowSound

namespace CertificateChecks.KernelSporSch.McLSylChk
open CFSG.KS
open CFSG.KS.SporSch.MOC
open CertificateChecks.KernelSporSch
set_option maxRecDepth 400000

public theorem ord0 : Nat.beq (ordK PMcL.LR 5) 898128000 = true := by quickRfl

end CertificateChecks.KernelSporSch.McLSylChk
