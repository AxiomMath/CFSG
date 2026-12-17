module

public import Certificates.Data.Kernel.Spor.Prim
import CFSG.Certificates.Kernel.Spor.PcompFacts
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

namespace CFSG.KS.McLAS
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Prim
open CFSG.KS.PF

public theorem _root_.CFSG.KS.MulH.pidn_pcomp_canon {n w t : Nat} (ht : canonK n w (mask w) (n * w) t = true) :
    pcomp n w (mask w) (pidn n w) t = t := by
  obtain ⟨hn, hw, hs, hlt⟩ := canon_facts ht
  have hn' : n < 2 ^ 32 := lt_of_lt_of_le hn (by norm_num)
  exact eq_of_fields (w_pos hw) (pcomp_shr _ _ hn' (w_pos hw)) hs fun i hi => by
    rw [pg_pcomp hn' hi, pg_pidn hn hw (hlt i hi)]

end CFSG.KS.McLAS
