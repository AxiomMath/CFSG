module

public import Certificates.Certificate4158
public import CFSG.Quasithin.H13.GoldschmidtU43NoL3Main
import Certificates.Kernel.U43Cls.Glue

public section

namespace CFSG.Quasithin.H13.U43

theorem stmtU43NoL32Local :
    StmtU43NoL32Local :=
  stmtU43NoL32Local_of_checks CertificateChecks.KernelU43Cls.noSeven_ok
    Certificates.certificate4158.1 Certificates.certificate4158.2.1
    Certificates.certificate4158.2.2.1

end CFSG.Quasithin.H13.U43
