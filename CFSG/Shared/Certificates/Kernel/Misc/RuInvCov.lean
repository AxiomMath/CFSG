module

public import CFSG.Certificates.Kernel.Spor.RawDefs
public import Certificates.Data.Kernel.PkPow
import CFSG.Certificates.Kernel.Misc.RuInvCov
import CFSG.Certificates.Kernel.Spor.RawSound

namespace CertificateChecks.KernelSporSch.J3KT
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.PkPow

public theorem countP_fix (n w p : Nat) :
    ((List.range n).countP fun x => (unpack n w p)[x]! == x) = nfix n w p := by
  unfold nfix
  rw [CFSG.KC.Misc.RuInv.P.foldN_count, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro x hx
  rw [WordF.getElem!_unpack, ite_eq_left (List.mem_range.1 hx), Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq]

end CertificateChecks.KernelSporSch.J3KT
