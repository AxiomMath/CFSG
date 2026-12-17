module

public import CFSG.Certificates.Kernel.SporSch.MOCChain
public import Certificates.Data.Kernel.Spor.MCount
public import CFSG.Certificates.Kernel.Spor.RawSound
public import CFSG.Certificates.Kernel.Spor.PrimSound
public import CFSG.Sporadic.Schreier.MathieuOddCoreCentral
public import CFSG.Sporadic.Schreier.MathieuOddCoreClasses
public import CFSG.Monster.B.Mathieu.Order
import CFSG.Certificates.Kernel.SporSch.ChainKEnum
import CFSG.Certificates.Kernel.SporSch.ChainKOdd
import CFSG.Certificates.Kernel.SporSch.ChainKRepsL
public import CFSG.Sporadic.Schreier.MathieuOddCoreWords

public section

namespace CFSG.KS.SporSch.MOC

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KS.M11 CFSG.KS.MEnum
open CFSG.Certificates CFSG.Sporadic.Schreier CFSG.Sporadic.Schreier.Native
open CFSG.Sporadic.Th.Native CFSG.Monster.B.Mathieu

variable {n w : Nat} {gens : List (Equiv.Perm (Fin n))} {words : List (List Int)} {k : Nat}
  {bv : Vector (Fin n) k} {PS PSI LR TR TRI : Nat → Nat} {kS BP NS CH : Nat}

theorem chainK_cosetCount (hn : 1 ≤ n) (hbs : bv.toList.Nodup)
    (hQ : ChainK n w gens words bv PS PSI LR TR TRI kS BP NS CH) {g₀ : Equiv.Perm (Fin n)}
    {G₀ e : Nat} (hg₀ : imageList g₀ = (unpack n w G₀).toList)
    (_hG₀ : canonK n w (mask w) (n * w) G₀ = true) (he : 0 < e) (hk : 0 < k) {CS : List Nat}
    (hCS : CS.length = rcnt (LR 0))
    (hc : ∀ k₀ < rcnt (LR 0), cntOrdK n w (mask w) (n * w) (pidn n w) LR TR k G₀ e k₀ =
      CS.getD k₀ 0) :
    (cosetOrderTables (certificate hn gens words bv hbs) g₀ e).length = CS.sum :=
  chainK_cosetCount' hQ hn hbs hg₀ he hk hCS hc

theorem chainK_repsTotal (hn : 1 ≤ n) (hbs : bv.toList.Nodup)
    (hQ : ChainK n w (gens) words bv PS PSI LR TR TRI kS BP NS CH)
    {gA gB : Equiv.Perm (Fin n)} {tA tB : List Nat}
    (hA : tA = imageList gA) (hB : tB = imageList gB) (hk : 0 < k)
    {mx my cap : Nat} {CL : List ClassDatum} {reps : List (Equiv.Perm (Fin n))}
    {ws : List (List Nat × Nat)} (hcls : allC (clsOneR n w tA tB mx cap) CL = true)
    (hR : reps.length = CL.length ∧ ∀ j < CL.length,
      imageList (reps.getD j 1) = (unpack n w (CL.getD j (0, 0, 0, [], [], [], [])).2.2.1).toList)
    (_hmx : 0 < mx) (hmy : 0 < my) {CW : List (List Nat)}
    (hCW : CW.length = CL.length ∧ ∀ j < CL.length, (CW.getD j []).length = rcnt (LR 0) ∧
      ∀ k₀ < rcnt (LR 0), cntWordK n w (mask w) (n * w) (pidn n w) LR TR k mx my ws
        (CL.getD j (0, 0, 0, [], [], [], [])).2.2.1 k₀ = (CW.getD j []).getD k₀ 0)
    (hne : allC (fun d => Nat.blt 0 (CFSG.KS.Mathieu.lenN d.2.2.2.2.2.2)) CL = true) :
    repsTotal n (pairTables gA gB) (pairTables gA⁻¹ gB⁻¹) (reps.map toTable)
        (orderTables (certificate hn gens words bv hbs) my) cap (wordsTest n mx my ws) =
      ((List.range CL.length).map fun j =>
        (CL.getD j (0, 0, 0, [], [], [], [])).2.2.2.2.2.2.length * (CW.getD j []).sum).sum :=
  chainK_repsTotal' hn hbs hQ hA hB hk hcls hR hmy hCW hne

theorem chainK_odd (hn : 1 ≤ n) (hbs : bv.toList.Nodup)
    (hQ : ChainK n w gens words bv PS PSI LR TR TRI kS BP NS CH) {mo : Nat} {W : Nat → Nat}
    (h : oddK n w (mask w) (n * w) (pidn n w) LR TR k mo W 0 (ordK LR k) = true) :
    oddWitnessOK n mo (allTables (certificate hn gens words bv hbs)) = true :=
  chainK_odd' hQ hn hbs h

end CFSG.KS.SporSch.MOC

end
