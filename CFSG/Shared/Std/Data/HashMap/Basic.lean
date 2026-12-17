module

public import Std.Data.HashMap.Basic
import CFSG.Std.Data.HashMap.Basic

namespace CFSG.KS.SporSch.LySvB

public theorem index_getD {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [Inhabited α] (pts : Array α) {n : Nat}
    (hinj : ∀ a < n, ∀ b < n, pts[a]! = pts[b]! → a = b) {k : Nat} (hk : k < n) :
    ((List.range n).foldl (fun m k => m.insert pts[k]! k) (∅ : Std.HashMap α Nat)).getD pts[k]! n = k := by
  rw [Std.HashMap.getD_eq_getD_getElem?, index_fold pts n hinj k hk]
  rfl

end CFSG.KS.SporSch.LySvB
