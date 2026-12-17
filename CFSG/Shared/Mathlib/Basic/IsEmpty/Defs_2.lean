module

public import CFSG.Certificates.Kernel.Orders.Mat
import Mathlib.Basic.IsEmpty.Defs

namespace CFSG.KC.MiscCoset.T46W.Aux
open CFSG.KC.Ord

public theorem listAnd_iff {α : Type} (g : α → Bool) (l : List α) :
    List.rec (motive := fun _ => Bool) true (fun w _ ih => andB (g w) ih) l = true ↔
      ∀ w ∈ l, g w = true := by
  induction l with
  | nil => simp
  | cons w l ih =>
    change andB (g w) (List.rec (motive := fun _ => Bool) true (fun w _ ih => andB (g w) ih) l) =
      true ↔ _
    rw [KS.SlpPc.slw_and, ih, List.forall_mem_cons]

end CFSG.KC.MiscCoset.T46W.Aux
