module

public import CFSG.Certificates.Kernel.J4Q.Rep
public import CFSG.Sporadic.J4.QTRankInvNative
public import Certificates.Kernel.J4Q.MatData
import Certificates.Kernel.J4Q.Mat

namespace CertificateChecks.KernelJ4F2
open CFSG.KC.J4Q
open CFSG.KD.J4Q
open CFSG.Sporadic.J4.QT
open CertificateChecks.KernelJ4Q
set_option maxRecDepth 400000

public theorem gInv0_enc : WfA (gInv 0) ∧ encR (gInv 0) = Ai := base_invs 0

end CertificateChecks.KernelJ4F2

namespace CertificateChecks.KernelJ4F2
open CFSG.KC.J4Q
open CFSG.KD.J4Q
open CFSG.Sporadic.J4.QT
open CertificateChecks.KernelJ4Q
set_option maxRecDepth 400000

public theorem gMat0_enc : WfA (gMat 0) ∧ encR (gMat 0) = A := base_gens 0

end CertificateChecks.KernelJ4F2

namespace CertificateChecks.KernelJ4F2
open CFSG.KC.J4Q
open CFSG.KD.J4Q
open CFSG.Sporadic.J4.QT
open CertificateChecks.KernelJ4Q
set_option maxRecDepth 400000

public theorem gMat1_enc : WfA (gMat 1) ∧ encR (gMat 1) = B := base_gens 1

end CertificateChecks.KernelJ4F2

namespace CertificateChecks.KernelJ4F2
open CFSG.KC.J4Q
open CFSG.KD.J4Q
open CFSG.Sporadic.J4.QT
open CertificateChecks.KernelJ4Q
set_option maxRecDepth 400000

public theorem gInv1_enc : WfA (gInv 1) ∧ encR (gInv 1) = Bi := base_invs 1

end CertificateChecks.KernelJ4F2
