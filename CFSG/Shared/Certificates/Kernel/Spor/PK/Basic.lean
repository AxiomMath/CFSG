module

public import CFSG.Certificates.Kernel.Enum.Defs
public import Certificates.Data.CFSGNative.ONSchreier.Compact
import CFSG.Certificates.Kernel.Spor.PK.Basic

namespace CertificateChecks.KernelSpor.ON5K
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.CH
open CFSG.ONSchreier
open CFSG.ONSchreier.Native
set_option maxRecDepth 400000

public theorem allBelowN_eq (n : Nat) (p : Nat → Bool) : allBelowN n p = allN n p := by
  rw [Bool.eq_iff_iff, CH.allBelowN_iff', CFSG.KS.PK.allN_iff]

end CertificateChecks.KernelSpor.ON5K
