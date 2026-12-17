module

public import CFSG.ClassicalInvolution.SmallCases.Sporadic.M23Inputs
public import Certificates.Kernel.SmallSpor.M23Data
import Certificates.Kernel.SmallSpor.M23Checks

namespace CertificateChecks.KernelSmallSpor.M23
open CFSG
open CFSG.Sporadic
open CFSG.Sporadic.Schreier
open CFSG.ClassicalInvolution

public theorem lenK : m23KGens1.length = EK.ng := by
  rw [Nat.eq_of_beq_eq_true nums.1, kGens_eq, List.length_map]
  rfl

end CertificateChecks.KernelSmallSpor.M23
