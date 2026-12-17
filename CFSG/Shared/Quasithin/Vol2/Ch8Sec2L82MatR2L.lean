module

public import CFSG.Quasithin.Vol2.Ch8Sec2L82MatR2S
import CFSG.Quasithin.Vol2.Ch8Sec2L82MatR2L

namespace CFSG.Quasithin.H13.Mat
open CFSG.Open
open CFSG.Quasithin
open CFSG.Quasithin.H
open CFSG.Quasithin.H.Mathieu
open CFSG.Quasithin.H.ModChk
open CFSG.Quasithin.H.Code22
open CFSG.Quasithin.H13
variable {V : Type} [CommGroup V] [Finite V] {H : Subgroup (MulAut V)} {X : Subgroup (MulAut V)}

public theorem row2_data
    (hXN : X ≤ Subgroup.normalizer (H : Set (MulAut V))) (hXe : IsElemAbelian2 X)
    (h : MathieuCode22 H ⊤ ⊥) (hX : rk ↥X = 5) (_hfX : rkIdx (fixV X) = 6) :
    ∃ e : V ≃* W10, H.map (congrHom e) = imgC mog22 ∧
      s828BPrime (imgC mog22) (X.map (congrHom e)) = maskSub 10 mb2B9 ∧
      perfectCore (imgC mog22 ⊓ stabSub (fixV (X.map (congrHom e)))) = imgC hbQ ∧
      fixV (X.map (congrHom e)) = UC := by
  have hXc : Nat.card ↥X = 2 ^ 5 := hX ▸ B1.card_elemAbelian hXe
  obtain ⟨e, hH, hU, hc1, hc2⟩ := code22_E32_comm_std h hXN (isElemAbelian2_iff.1 hXe) hXc
  have hU' : fixV (X.map (congrHom e)) = UC := hU
  have hB := std2_BPrime_eq (X.map (congrHom e)) hU' hc1 hc2
  exact ⟨e, hH, hB,
    (congrArg (fun U => perfectCore (imgC mog22 ⊓ stabSub U)) hU').trans perfectCore_stab_UC, hU'⟩

end CFSG.Quasithin.H13.Mat
