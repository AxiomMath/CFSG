module

public import CFSG.LocalAnalysis.ComponentInitial.ChevSp6EpsOneOqData
import Mathlib.Data.Nat.Cast.Order.Ring

namespace CFSG.KC.Misc.Sp6.Snd
open CFSG.LocalAnalysis.ComponentInitial.ChevSp6EpsOne
open CFSG.EvenSmallLie.OmegaEight.SpBranch (xorBits xorBits_succ xorBits_zero xorBits_lt)

public theorem evalV_lt' {l : List ℕ} (hl : ∀ x ∈ l, x < 64) (v : ℕ) : evalV l v < 64 := by
  have h := xorBits_lt (n := 6) (f := fun j => l.getD j 0) (fun j _ => by
    rw [List.getD_eq_getElem?_getD]
    rcases h : l[j]? with _ | a
    · simp
    · exact hl a (List.mem_of_getElem? h)) v
  exact h

end CFSG.KC.Misc.Sp6.Snd
