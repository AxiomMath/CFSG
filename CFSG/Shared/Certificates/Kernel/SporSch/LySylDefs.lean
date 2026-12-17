module

public import CFSG.Certificates.Kernel.SporSch.LySylDefs
public import CFSG.Sporadic.Schreier.LyCheckSylow

namespace CFSG.KS.SporSch.LySylP.Derived
open CFSG.KS
open CFSG.Sporadic.LySchreier.Native
open CFSG.KS.SporSch.LySyl

public theorem tm_eq {MT : Nat → Nat} {n i j : Nat} (hi : i < n) (hj : j < n) :
    tm (TBL MT n) i j = tmK MT i j := by
  unfold tm TBL
  rw [CFSG.KS.SporSch.LyLoop.ofFn_getP (fun i => Array.ofFn (n := n) fun j => tmK MT i j.val) hi,
    CFSG.KS.SporSch.LyLoop.ofFn_getP (fun j => tmK MT i j) hj]

end CFSG.KS.SporSch.LySylP.Derived
