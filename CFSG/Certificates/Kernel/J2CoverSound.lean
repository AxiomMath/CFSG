
module

public import CFSG.Certificates.Kernel.Child3Sound
public import CFSG.LocalAnalysis.ComponentClassification.J2CoverKernelNative
public import CFSG.LocalAnalysis.ComponentClassification.J2CoverExternalNative
public import Certificates.Data.Kernel.Misc.ArrEnum
import CFSG.Certificates.Kernel.J2CoverSnd.Chain
import CFSG.Certificates.Kernel.J2CoverSnd.Closed
import CFSG.Certificates.Kernel.J2CoverSnd.Packed

public section

namespace CFSG.KC.J2Cover

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KC.Child3 CFSG.Monster.B.Co2.Native
open CFSG.Certificates.Native CFSG.Sporadic.Th.Native CFSG.Sporadic.Schreier.Native
open CFSG.ComponentClassification.J2Cover

theorem ordW_unpack {n w m : Nat} {ws : List Nat} (hm : 0 < m)
    (hc : ∀ X ∈ ws, canonK n w (mask w) (n * w) X = true)
    (hne : ws ≠ [] := by exact List.cons_ne_nil _ _) :
    ordW n (ws.map fun X => arrTable n (unpack n w X)) m = ordPK n w m (prodK n w ws) :=
  Snd.ordW_unpack' hm hne hc

theorem repSizes_sound {n w g N cap : Nat} {GP GIP CI E P L K S SI : Nat → Nat}
    {CS OFF : List Nat} {gens gensInv : Array Table} {reps : List Table}
    (hg : gens.size = g ∧ gensInv.size = g ∧ ∀ l < g, gens[l]! = arrTable n (unpack n w (GP l)) ∧
      gensInv[l]! = arrTable n (unpack n w (GIP l)))
    (hgc : ∀ l < g, canonK n w (mask w) (n * w) (GP l) = true ∧
      canonK n w (mask w) (n * w) (GIP l) = true)
    (hreps : reps = (List.range CS.length).map fun i => arrTable n (unpack n w (E (lget OFF i))))
    (hoff : offOK CS OFF N = true) (hpos : allL (fun c => Nat.blt 0 c) CS = true)
    (h : ∀ j < N, repK n w GP GIP g CS OFF CI E P L K S SI N cap j = true) :
    repSizes n gens gensInv reps cap = CS :=
  repSizes_of_rec hg hgc hoff h (allL_pos hpos) hreps

theorem closedOK_sound {n w g N cap : Nat} {GP GIP CI E P L K S SI : Nat → Nat}
    {CS OFF : List Nat} {gens gensInv : Array Table}
    (hg : gens.size = g ∧ gensInv.size = g ∧ ∀ l < g, gens[l]! = arrTable n (unpack n w (GP l)) ∧
      gensInv[l]! = arrTable n (unpack n w (GIP l)))
    (hgc : ∀ l < g, canonK n w (mask w) (n * w) (GP l) = true ∧
      canonK n w (mask w) (n * w) (GIP l) = true)
    (hinv : ∀ l < g, pcomp n w (mask w) (GP l) (GIP l) = pidn n w)
    (hoff : offOK CS OFF N = true) (hpos : allL (fun c => Nat.blt 0 c) CS = true)
    (h : ∀ j < N, repK n w GP GIP g CS OFF CI E P L K S SI N cap j = true) (hn : n = 315) :
    ∀ i < CS.length, CFSG.ComponentClassification.J2Cover.Kernel.closedOK gens gensInv
      (conjClosure n gens gensInv (arrTable n (unpack n w (E (lget OFF i)))) cap).1 = true :=
  Snd.closedOK_of_rec hg hgc hinv hoff h (allL_pos hpos) hn

end CFSG.KC.J2Cover

end
