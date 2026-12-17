module

public import CFSG.Sporadic.SuzRecog.SuzL34Cert.CheckClosure
import Certificates.Kernel.Sporadic.OddCore.SuzClF

namespace CertificateChecks.KernelSpor.SuzClF
open CFSG.Sporadic.SuzRecog.SuzL34Cert
open CertificateChecks.KernelSpor
set_option maxRecDepth 400000

public theorem l1TabsClosureCheck_true : l1TabsClosureCheck () = true := by
  unfold l1TabsClosureCheck
  exact closure_true hL l1Tabs_eq

end CertificateChecks.KernelSpor.SuzClF
