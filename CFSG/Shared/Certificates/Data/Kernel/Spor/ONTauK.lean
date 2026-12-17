module

public import Certificates.Data.Kernel.Spor.ONTauK
import CFSG.Certificates.Kernel.Spor.PackFld

namespace CFSG.KS.ONC
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.ON
open CFSG.KC.Ord
open CFSG.KS.Ord

public theorem gensK_eq (mul : Nat → Nat → Nat) (L : Int → Nat) (one : Nat) (gw : List (List Int))
    (k : List Nat → Bool) :
    gensK mul L one gw k = k (gw.map fun w => wordK mul L w one) := by
  unfold gensK
  suffices h : ∀ (gw : List (List Int)) (Gs : List Nat),
      List.rec (motive := fun _ => List Nat → Bool) (fun G => k G.reverse)
        (fun w _ ih G => strictB (wordK mul L w one) fun g => ih (g :: G)) gw Gs =
        k (Gs.reverse ++ gw.map fun w => wordK mul L w one) by
    simpa using h gw []
  intro gw
  induction gw with
  | nil => intro Gs; simp
  | cons w gw ih =>
    intro Gs
    change strictB (wordK mul L w one) (fun g => List.rec (motive := fun _ => List Nat → Bool)
      (fun G => k G.reverse) (fun w _ ih G => strictB (wordK mul L w one) fun g => ih (g :: G))
        gw (g :: Gs)) = _
    rw [PackFld.strictB_eqP, ih]
    simp

end CFSG.KS.ONC
