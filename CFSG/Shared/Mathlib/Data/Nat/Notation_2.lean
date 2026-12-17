module

public import Certificates.Data.Kernel.LocalQT.Small
import Mathlib.Data.Nat.Notation

namespace CFSG.KC.Misc.M12Hyp
open CFSG.KC.LQT.S

public theorem lenL_eq (l : List ℕ) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    change Nat.succ (lenL t) = _
    rw [ih, List.length_cons]

end CFSG.KC.Misc.M12Hyp
