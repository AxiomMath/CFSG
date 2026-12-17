module

public import CFSG.ClassicalInvolution.SmallCases.Sporadic.M23Inputs
import CFSG.Sporadic.Schreier.MathieuOddCoreM23
import Certificates.Kernel.SporSch.Mathieu.M23Facts

namespace CertificateChecks.KernelSmallSpor.M23
open CFSG
open CFSG.Sporadic
open CFSG.Sporadic.Schreier
open CFSG.Certificates
open CFSG.Sporadic.Schreier.Native
open CFSG.ClassicalInvolution

public theorem mem_K (g : Equiv.Perm (Fin 23)) :
    g ∈ enumerationTab m23CentQ1 ↔ g ∈ Subgroup.closure {s | s ∈ m23KGens1} := by
  rw [mem_enumerationTab_iff m23CentQ1 KernelSporSch.M23OC.cent1.1, m23CentQ1,
    certificate_originalSubgroup, kGens_eq]

end CertificateChecks.KernelSmallSpor.M23
