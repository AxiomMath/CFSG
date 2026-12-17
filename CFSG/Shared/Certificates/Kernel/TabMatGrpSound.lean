module

public import CFSG.Certificates.Kernel.TabMatGrpSound
public import CFSG.Sporadic.J3.Group
public import Certificates.Kernel.LocalComp.J3Seeds

namespace CertificateChecks.KernelJ3E27
open CFSG.KC.TabMatGrp
open CFSG.Sporadic.J3
open CFSG.Sporadic.J3.Native
open CertificateChecks.KernelLC.J3Ops

public theorem MatP_B : MatP 80 SB.M = mB j3Data := by
  unfold MatP
  rw [← CFSG.KC.Co1F2.bind_sound SB.bind, ← SB.eq]
  exact CFSG.Sporadic.SmallF2.rowsMatrix_rowsOfPayload _ _

end CertificateChecks.KernelJ3E27

namespace CertificateChecks.KernelJ3E27
open CFSG.KC.TabMatGrp
open CFSG.Sporadic.J3
open CFSG.Sporadic.J3.Native
open CertificateChecks.KernelLC.J3Ops

public theorem MatP_A : MatP 80 SA.M = mA j3Data := by
  unfold MatP
  rw [← CFSG.KC.Co1F2.bind_sound SA.bind, ← SA.eq]
  exact CFSG.Sporadic.SmallF2.rowsMatrix_rowsOfPayload _ _

end CertificateChecks.KernelJ3E27
