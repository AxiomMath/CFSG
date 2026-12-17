module

public import CFSG.Certificates.Kernel.Spor.RawOrbHead
public import CFSG.Sporadic.SuzOddCore.InvPerms
public import Certificates.Kernel.Sporadic.OddCore.Suz2302

namespace CertificateChecks.KernelSpor.S129061
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.Raw.Orb
open CFSG.Sporadic.SuzOddCore
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CertificateChecks.KernelSpor
set_option maxRecDepth 400000

public theorem prep_tP {i : Nat} (hi : i < 4) :
    PRep 1782 11 (SuzTP i) (suzInv i) := by
  have h := rep_suzInv hi
  rw [(OddCore.rep_facts hi).1] at h
  exact prep_of_rep h

end CertificateChecks.KernelSpor.S129061
