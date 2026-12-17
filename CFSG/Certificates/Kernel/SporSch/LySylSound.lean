module

public import CFSG.Sporadic.Schreier.LyCheckSylow
public import CFSG.Certificates.Kernel.SporSch.LySylDefs
import CFSG.Certificates.Kernel.SporSch.LySylPMulTab
import CFSG.Certificates.Kernel.SporSch.LySylPNextEA
import CFSG.Certificates.Kernel.SporSch.LySylPBfs
import CFSG.Certificates.Kernel.SporSch.LySylPTable
import CFSG.Certificates.Kernel.SporSch.LySylPConv
import CFSG.Certificates.Kernel.SporSch.LySylPDerived

public section

namespace CFSG.KS.SporSch.LySyl

open CFSG.KC.Enum CFSG.KC.Ord CFSG.KS CFSG.KS.SporSch.LyM CFSG.Sporadic.LySchreier.Native

theorem mulTab_sound {n : Nat} {MT W PL : Nat → Nat} (hn0 : 0 < n) (hn : n ≤ 256)
    (hpl : ∀ j < n, plOK W PL n j = true) (hrow : ∀ i < n, rowOK MT W PL n i = true) :
    mulTabOf n (Array.ofFn (n := n) fun i => parK PL i.val) (Array.ofFn (n := n) fun i => labK PL i.val)
        (Array.ofFn (n := 6) fun k => Array.ofFn (n := n) fun h => lamK W k.val h.val) = TBL MT n ∧
      mulTabOK (TBL MT n) n (Array.ofFn (n := n) fun i => parK PL i.val)
        (Array.ofFn (n := n) fun i => labK PL i.val)
        (Array.ofFn (n := 6) fun k => Array.ofFn (n := n) fun h => lamK W k.val h.val) = true := by
  exact LySylP.MulTab.mulTab_sound hn0 hn hpl hrow

theorem nextEA_sound {n nN : Nat} {MT NM : Nat → Nat} {L L' : List (List Nat)} {CT : Nat → Nat}
    (hn : n ≤ 256) (hrows : ∀ i < n, ∀ j < n, tmK MT i j < n)
    (hL : ∀ E ∈ L, incL E = true ∧ CFSG.KS.Mathieu.allLtN n E = true)
    (hrun : ∀ t < L.length, eaOne MT NM n nN (maskL (L.getD t [])) (lenL (L.getD t [])) (CT t) =
      CT (Nat.succ t))
    (hC0 : CT 0 = 0) (hCn : CT L.length = nN) (hnN : nN < 1048576) (hlen : L'.length = nN)
    (hNM : ∀ j < nN, listOfM (NM j) n (L'.getD j []) = true) :
    nextEA (TBL MT n) n L = L' ∧ extOK (TBL MT n) n L L' = true := by
  exact LySylP.NextEA.nextEA_sound hn hrows hL hrun hC0 hCn hnN hlen hNM

theorem conv_sound {cs : List Char} {CL : List (Nat × List Int)} (hend : ∀ c ∈ cs.getLast?, c = '\n')
    (h : convK cs CL = true) :
    (((String.ofList cs).splitOn "\n").filter (· != "")).map (fun line =>
      match line.splitOn " : " with
      | [k, w] => (k.toNat!, parseInts w)
      | _ => (0, [])) = CL := by
  exact LySylP.Conv.conv_sound hend h

end CFSG.KS.SporSch.LySyl

end
