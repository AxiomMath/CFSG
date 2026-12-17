module

public import CFSG.ClassicalInvolution.SmallCases.Sporadic.M12Inputs
public import Certificates.Kernel.SmallSpor.M12Data
import Certificates.Kernel.SmallSpor.M12Checks

namespace CertificateChecks.KernelSmallSpor.M12
open CFSG
open CFSG.Sporadic
open CFSG.Sporadic.Schreier
open CFSG.Sporadic.Mathieu
open CFSG.ClassicalInvolution

public theorem lenK1 : m12KGens1.length = EK1.ng := by
  rw [Nat.eq_of_beq_eq_true nums.1, k1_eq, List.length_map]
  rfl

end CertificateChecks.KernelSmallSpor.M12
