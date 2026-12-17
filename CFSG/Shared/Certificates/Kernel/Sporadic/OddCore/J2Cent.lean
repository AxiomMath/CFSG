module

public import CFSG.Certificates.Kernel.Spor.MulHSound
public import Certificates.Kernel.Sporadic.OddCore.J2Cent
import Certificates.Kernel.Sporadic.OddCore.MulHGlue

namespace CertificateChecks.KernelSpor.J2Fus
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.MulH
open CFSG.Sporadic.SmallOddCore
open CFSG.Sporadic.SmallOddCore.Native
open CFSG.Sporadic.Th.Native
open CertificateChecks.KernelSpor

public theorem tabF {k : Nat} (hk : k < 42) : j2CentTbl k = tabT (unpack 315 9 (J2CentT.F k)) := by
  rw [← OddCore.j2CentTbl_eq hk, tabT_natArr]

end CertificateChecks.KernelSpor.J2Fus
