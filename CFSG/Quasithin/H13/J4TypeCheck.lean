module

public import CFSG.Quasithin.H13.J4Core
public meta import CFSG.Quasithin.H13.J4Core
public meta import CFSG.Quasithin.H13.J4Defs
public meta import Certificates.Data.CFSGNative.H13.J4Elems
public import CFSG.Quasithin.H13.J4TypeCheckInputs
import Certificates.Kernel.J4F2.H13

public section

namespace CFSG.Quasithin.H13.J4

open CFSG.Sporadic.J4.Native CFSG.Quasithin.H13.J4.Native

theorem plusChecks_eq : plusChecks = true :=
  CertificateChecks.KernelJ4F2.c7017.2.1

theorem genChecks_eq : genChecks = true :=
  CertificateChecks.KernelJ4F2.c7017.2.2.1

end CFSG.Quasithin.H13.J4
