module

public import CFSG.LieType.Multipliers.U43Bridge
public import Certificates.Kernel.Multipliers.U43BChain
import Certificates.Kernel.Multipliers.U43BFacts

namespace CertificateChecks.Batch27800
open CFSG.KS.Raw.Orb (PRep prep_of_rep permOK_facts)
open CFSG.LieType.Multipliers.U43
set_option maxRecDepth 400000

public theorem prep_B : PRep 820 10 (KernelU43B.C.S 1) (psi yElt) := by
  apply prep_of_rep
  rw [← KernelU43B.unpack_of_bind (by decide) KernelU43B.bindB]
  exact rep_tabB

end CertificateChecks.Batch27800

namespace CertificateChecks.Batch27800
open CFSG.KS.Raw.Orb (PRep prep_of_rep permOK_facts)
open CFSG.LieType.Multipliers.U43
set_option maxRecDepth 400000

public theorem prep_A : PRep 820 10 (KernelU43B.C.S 0) (psi xElt) := by
  apply prep_of_rep
  rw [← KernelU43B.unpack_of_bind (by decide) KernelU43B.bindA]
  exact rep_tabA

end CertificateChecks.Batch27800
