module

public import CFSG.Certificates.Kernel.Spor.MulHSound
public import Certificates.Kernel.Sporadic.OddCore.J3Cent
import Certificates.Kernel.Sporadic.OddCore.MulHGlue

namespace CertificateChecks.Batch12625
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.MulH
open CFSG.Sporadic.SmallOddCore
open CFSG.Sporadic.Th.Native
open CFSG.Sporadic.SmallOddCore.Native
open CertificateChecks.KernelSpor
open CertificateChecks.KernelSpor.OddCore

public theorem tbl_eq {k : Nat} (hk : k < 31) : j3CentTbl k = tabT (unpack 6156 13 (J3CentP k)) := by
  rw [← j3CentTbl_eq hk, tabT_natArr]

end CertificateChecks.Batch12625
