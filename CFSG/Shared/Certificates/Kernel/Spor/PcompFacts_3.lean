module

public import CFSG.Certificates.Kernel.LocalCompTits.Defs
import CFSG.Certificates.Kernel.Spor.PcompFacts

namespace CFSG.KC.LocalComp.TitsSound.Chain
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.PF
open CFSG.Sporadic.Th.Native
open CFSG.KC.LocalComp.Tits

public theorem ap_tabP_lt {N P i : Nat} (hi : i < N) : ap (tabP N P) i = pg 11 (mask 11) P i := by
  unfold ap
  rw [tabP_get hi, UInt32.toNat_ofNat']
  have := pg_lt 11 P i
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by simpa using this) (by decide))

end CFSG.KC.LocalComp.TitsSound.Chain
