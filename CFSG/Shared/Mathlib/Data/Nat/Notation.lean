module

public import Certificates.Data.Kernel.LocalQT.Perm
import Mathlib.Data.Nat.Notation

namespace CFSG.KC.Misc.M12Hyp
open CFSG.KC.Ord
open CFSG.KC.LQT.P

public theorem allL_iff (l : List ℕ) (f : ℕ → Bool) : allL l f = true ↔ ∀ x ∈ l, f x = true := by
  induction l with
  | nil => exact ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => rfl⟩
  | cons x t ih =>
    change andB (f x) (allL t f) = true ↔ _
    rw [KS.SlpPc.slw_and, ih, List.forall_mem_cons]

end CFSG.KC.Misc.M12Hyp
