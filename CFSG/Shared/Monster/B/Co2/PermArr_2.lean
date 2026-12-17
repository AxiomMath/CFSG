module

public import CFSG.Monster.B.Co2.PermArr
public import Certificates.Data.CFSGNative.KGroups.Perm

namespace CFSG.GH74.KGroups.NativeChecks
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CFSG.KGroups.Native
variable {n : ℕ}

public theorem rep_powA {a : Array ℕ} {σ : Equiv.Perm (Fin n)} (h : Rep n a σ) (k : ℕ) :
    Rep n (powA n a k) (σ ^ k) := by
  induction k with
  | zero => simpa [powA] using (rep_idA (n := n))
  | succ k ih =>
    rw [pow_succ']
    exact rep_compA h ih

end CFSG.GH74.KGroups.NativeChecks
