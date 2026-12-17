module

public import CFSG.OddTranspositions.PartThree.Eleven.Minus.LocalCheck
import Certificates.Kernel.MinusDerived.A5Facts

namespace CertificateChecks.KernelMinusA5
open CFSG.OddTranspositions.PartThree

public theorem localCheck : minusLocalCheck () = true := by
  simp only [minusLocalCheck, validL, ordA, sqB, conjB, notMemB, commF, enumOKF, simpleF,
    Bool.and_self]

end CertificateChecks.KernelMinusA5
