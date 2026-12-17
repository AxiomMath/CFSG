module

public import CFSG.Certificates.Kernel.Spor.PcompFacts
public import Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.KLC.E8
open CFSG.KC.Enum
open CFSG.KS

public theorem fld_pmk {n w : Nat} {f : Nat → Nat} (hn : n < 16777216) (hf : ∀ x < n, f x < 2 ^ w) :
    PF.Fld w (pmk n w f) (fun i => if i < n then f i else 0) := by
  have hc := PF.clog_spec hn
  have h := PF.fld_pmkT n w f hf (clog n) 0
  have e : pmk n w f = pmkT n w f (clog n) 0 := by
    unfold pmk
    rw [PF.strictN_eqP]
  rw [e]
  refine PF.fld_congr h fun i => ?_
  by_cases hi : i < n
  · have h2 : i < 2 ^ clog n := by omega
    simp [hi, h2]
  · simp [hi]

end CFSG.KLC.E8
