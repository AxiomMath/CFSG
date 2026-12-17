module

public import Certificates.Data.CFSGNative.CTIB.Lift
public import Certificates.Kernel.BabyMonster.CTIB.CosetQData
public import Certificates.Kernel.BabyMonster.CTIB.QBridge
import CFSG.Certificates.Kernel.Common.Harness
import Certificates.Kernel.BabyMonster.CTIB.CosetQStep

namespace CertificateChecks.KernelBM.CTIB.QK
open CFSG.KC.BM
open CFSG.KC.BM.CosetQ
open CFSG.Monster.B.CTIB.Native
open CertificateChecks.KernelBM.CTIB

public theorem lo_eq : LOq = loOf (gArr ()) := Nat.eq_of_beq_eq_true (by quickRfl)

end CertificateChecks.KernelBM.CTIB.QK
