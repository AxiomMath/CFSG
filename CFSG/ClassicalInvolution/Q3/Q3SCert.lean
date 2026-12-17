module

public import CFSG.ClassicalInvolution.Q3.Q3SMain
public import Certificates.Certificate270000
import Certificates.Kernel.Q3Wit.Glue

public section

namespace CFSG.ClassicalInvolution.Q3

theorem sectionalFourNonLie3_proved : SectionalFourNonLie3 :=
  sectionalFourNonLie3_of_checks CertificateChecks.KernelQ3Wit.j2_check CertificateChecks.KernelQ3Wit.j3_check

end CFSG.ClassicalInvolution.Q3
