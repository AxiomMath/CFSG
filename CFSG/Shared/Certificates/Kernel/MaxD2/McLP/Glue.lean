module

public import Certificates.Data.McLFiveLocalP
import Certificates.Kernel.MaxD2.McLP.Glue

namespace CertificateChecks.KernelMaxD2.McLP
open CFSG.KS
open CFSG.KS.MaxD2
open CFSG.KS.PEnum
open Certificates.MaxD2Heis
set_option maxRecDepth 400000

public theorem mcl_heis : checkHeis mclFiveDataP = true := checkHeis_of hypsH

end CertificateChecks.KernelMaxD2.McLP
