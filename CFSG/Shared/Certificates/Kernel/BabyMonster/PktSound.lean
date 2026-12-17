module

public import CFSG.Certificates.Kernel.BabyMonster.PktBind.Text
public import CFSG.Certificates.Kernel.BabyMonster.PktDecode
import CFSG.Certificates.Kernel.BabyMonster.PktBind.Check0
import CFSG.Certificates.Kernel.BabyMonster.PktSound
import CFSG.Certificates.Kernel.Common.Harness
import Certificates.Kernel.BabyMonster.ForallLt
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace CertificateChecks.KernelBM.Pkt
open CFSG.KC.BM
open CFSG.KC.BM.Pkt

public theorem pieces_ok : piecesOK CFSG.KD.PktBind.CH = true := by quickRfl

end CertificateChecks.KernelBM.Pkt
