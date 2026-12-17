
module

public import Certificates.Kernel.J2Cover.K20B
public import CFSG.Monster.B.Co2.PermArr
import CFSG.Certificates.Kernel.Common.Harness
import Mathlib.Tactic.IntervalCases

public section

set_option maxRecDepth 400000

namespace CertificateChecks.KernelJ2Cover

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KC.Child3 CFSG.KC.J2Cover
open CFSG.KC.Misc.ArrEnum CFSG.KC.DecText TxtExternal
open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.Sporadic.Th.Native
open CFSG.Sporadic.Schreier.Native CFSG.ComponentClassification.J2Cover
open CFSG.ComponentClassification.J2Cover.External
open CFSG.Monster.B.Co2 (allLt_iff)

@[expose] noncomputable def CA (k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (packL 9 (natsK C.commArrs.c0)).1
    (fun j _ => Nat.rec (motive := fun _ => Nat) (packL 9 (natsK C.commArrs.c1)).1
      (fun j' _ => Nat.rec (motive := fun _ => Nat) (packL 9 (natsK C.commArrs.c2)).1
        (fun _ _ => (packL 9 (natsK C.commArrs.c3)).1) j') j) k

theorem hCA (k : Nat) (hk : k < 4) : commArrs[k]! = unpack 315 9 (CA k) := by
  interval_cases k
  · exact bind_txt rfl C.commArrs.e0 (by quickRfl) (by quickRfl)
  · exact bind_txt rfl C.commArrs.e1 (by quickRfl) (by quickRfl)
  · exact bind_txt rfl C.commArrs.e2 (by quickRfl) (by quickRfl)
  · exact bind_txt rfl C.commArrs.e3 (by quickRfl) (by quickRfl)

theorem hFU : fusionArr = unpack 315 9 FU :=
  bind_txt rfl C.fusionArr.e0 (by quickRfl) (by quickRfl)

theorem kCAi : allN 4 (fun k => invEqK 315 9 (mask 9) (315 * 9) (CA k)
    (pinvS 315 9 (mask 9) (CA k))) = true := by
  quickRfl

theorem kCAc : allN 4 (fun k => canonK 315 9 (mask 9) (315 * 9) (CA k)) = true := by quickRfl

theorem kCAci : allN 4 (fun k => canonK 315 9 (mask 9) (315 * 9) (pinvS 315 9 (mask 9) (CA k))) =
    true := by
  quickRfl

theorem kCAz : allN 4 (fun k => Nat.beq (Nat.shiftRight (CA k) (315 * 9)) 0) = true := by quickRfl

theorem kCAs : allN 4 (fun k =>
    siftK 315 9 (mask 9) (315 * 9) (pidn 315 9) FD.LR FD.TRI FD.BP 1 0 (CA k)) = true := by
  quickRfl

@[expose] noncomputable def commP (A B : Nat) : Nat :=
  pcomp 315 9 (mask 9) A (pcomp 315 9 (mask 9) B (pcomp 315 9 (mask 9) (pinvS 315 9 (mask 9) A)
    (pinvS 315 9 (mask 9) B)))

theorem commArr_of {a b : Array Nat} {A B : Nat} (ha : a = unpack 315 9 A) (hb : b = unpack 315 9 B)
    (iA : invEqK 315 9 (mask 9) (315 * 9) A (pinvS 315 9 (mask 9) A) = true)
    (iB : invEqK 315 9 (mask 9) (315 * 9) B (pinvS 315 9 (mask 9) B) = true)
    (cA : CnN 315 9 A) (cB : CnN 315 9 B) (cAi : CnN 315 9 (pinvS 315 9 (mask 9) A))
    (cBi : CnN 315 9 (pinvS 315 9 (mask 9) B)) :
    commArr a b = unpack 315 9 (commP A B) := by
  unfold commArr commP
  rw [ha, hb, (invEqK_sound iA).1, (invEqK_sound iB).1, compA_unpackN cAi cBi,
    compA_unpackN cB (canon_pcN cAi cBi), compA_unpackN cA (canon_pcN cB (canon_pcN cAi cBi))]

end CertificateChecks.KernelJ2Cover

end
