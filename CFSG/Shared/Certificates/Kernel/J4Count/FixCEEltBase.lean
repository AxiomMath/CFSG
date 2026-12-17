module

public import Certificates.Kernel.J4Count.FixCEEltBase
import CFSG.Sporadic.J4.QTRankInvProof

namespace CertificateChecks.KernelJ4Count.Prim
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4.Native
open CFSG.Sporadic.J4.QT
open CFSG.KD.J4Q (rm Ai Bi)
open CertificateChecks.KernelJ4Count.FixCE (PR PR_of inv_smul_PR)
open scoped Matrix
set_option maxRecDepth 400000

public theorem PR_Ai : PR (a⁻¹ : J) Ai :=
  PR_of (m := Ai) (CertificateChecks.KernelJ4Q.base_invs 0) (Mx_a_inv CertificateChecks.KernelJ4Q.matFacts)

end CertificateChecks.KernelJ4Count.Prim

namespace CertificateChecks.KernelJ4Count.Prim
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4.Native
open CFSG.Sporadic.J4.QT
open CFSG.KD.J4Q (rm Ai Bi)
open CertificateChecks.KernelJ4Count.FixCE (PR PR_of inv_smul_PR)
open scoped Matrix
set_option maxRecDepth 400000

public theorem PR_Bi : PR (b⁻¹ : J) Bi :=
  PR_of (m := Bi) (CertificateChecks.KernelJ4Q.base_invs 1) (Mx_b_inv CertificateChecks.KernelJ4Q.matFacts)

end CertificateChecks.KernelJ4Count.Prim
