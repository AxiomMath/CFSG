module

public import Certificates.Data.Kernel.GFR3K
public import CFSG.Certificates.Kernel.FiveLocKSound
public import CFSG.HardMathSupport.Solomon.Coordinator.GFR3Kit
public import CFSG.Certificates.Kernel.Spor.PcompFacts
import CFSG.Mathlib.Data.Finset.Card
import CFSG.Shared.Mathlib.Algebra.Group.Nat.Defs_21

public section

namespace CFSG.KC.GFR3K

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum CFSG.KC.B3S3K CFSG.KC.FiveLocK
open CFSG.Monster.B.Co2.Native CFSG.RankThree.Native CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Monster.B.Co2 (allLt_iff)

theorem commPK_eq {n w : ℕ} (hn : n < 2 ^ 32) (h1 : 1 < n) (p q : ℕ) :
    commPK n w p q = FiveLocK.commK n w p q := by
  unfold commPK
  cases h : FiveLocK.commK n w p q with
  | false => simp only [Bool.and_false]
  | true =>
    have e : cm n w p q = cm n w q p := Nat.eq_of_beq_eq_true h
    have ht : ∀ t < n, commAtK w p q t = true := by
      intro t ht
      have h' := congrArg (fun r => pg w (mask w) r t) e
      simp only [cm, CFSG.KS.PF.pg_pcomp hn ht] at h'
      simp only [commAtK, h', Nat.beq_refl]
    simp only [ht 0 (by omega), ht 1 h1, Bool.and_self]

theorem gfr3AtPK_eq {n w : ℕ} (hn : n < 2 ^ 32) (h1 : 1 < n) (N : ℕ) (T : ℕ → ℕ)
    (Nc e f i : ℕ) : gfr3AtPK n w N T Nc e f i = gfr3AtK n w N T Nc e f i := by
  have hc : gfr3CntPK n w N T = gfr3CntK n w N T := by
    funext x
    unfold gfr3CntPK gfr3CntK
    simp only [commPK_eq hn h1]
  unfold gfr3AtPK gfr3AtK
  rw [hc]

variable {n w : ℕ} (hw : szOK n w = true)
include hw

theorem commCount_eq {pts : Array (Array ℕ)} {N : ℕ} {T : ℕ → ℕ} (hs : pts.size = N)
    (hT : ∀ i < N, pts[i]! = unpack n w (T i)) (hp : ∀ i < N, permB n w (T i) = true)
    {x : ℕ} (hx : permB n w x = true) :
    gfr3CommCount n pts (unpack n w x) = gfr3CntK n w N T x := by
  unfold gfr3CommCount gfr3CntK
  rw [hs, card_filter_range, O8.OrthPf.sumN_ind]
  congr 1
  apply List.filter_congr
  intro j hj
  rw [hT j (List.mem_range.1 hj), commA_unpack hw (hp j (List.mem_range.1 hj)) hx]

theorem gfr3ClassOK_of {pts : Array (Array ℕ)} {N : ℕ} {T : ℕ → ℕ} (hs : pts.size = N)
    (hT : ∀ i < N, pts[i]! = unpack n w (T i)) (hp : ∀ i < N, permB n w (T i) = true)
    {Nc e f : ℕ} (h : ∀ i < N, gfr3AtK n w N T Nc e f i = true) :
    gfr3ClassOK n pts Nc e f = true := by
  unfold gfr3ClassOK
  rw [allLt_iff]
  intro i hi
  rw [hs] at hi
  have hi' := h i hi
  unfold gfr3AtK at hi'
  rw [hT i hi, powEq_id hw (hp i hi), powEq_id hw (hp i hi), eqA_id hw (hp i hi),
    commCount_eq hw hs hT hp (hp i hi)]
  exact hi'

end CFSG.KC.GFR3K

end
