module

public import CFSG.Quasithin.Vol2.Ch8Sec2L82MatR4S
import CFSG.Quasithin.Background.HLURows
import CFSG.Quasithin.Vol2.Ch8Sec2L82MatR4L

namespace CFSG.Quasithin.H13.Mat
open CFSG.Open
open CFSG.Monster.Code
open CFSG.Quasithin
open CFSG.Quasithin.H
open CFSG.Quasithin.H.Mathieu
open CFSG.Quasithin.H.ModChk
open CFSG.Quasithin.H.ZTrans
open CFSG.Quasithin.H.LU
open CFSG.Quasithin.H.Coc24
open CFSG.Quasithin.H13
variable {V : Type} [CommGroup V] [Finite V] {H : Subgroup (MulAut V)} {X : Subgroup (MulAut V)}

public theorem row4_data
    (hXN : X ≤ Subgroup.normalizer (H : Set (MulAut V))) (hXe : IsElemAbelian2 X)
    (h : MathieuCocode24 H ⊤ ⊥) (hX : rk ↥X = 6) (hfX : rk ↥(fixV X) = 3) :
    ∃ e : V ≃* W11, H.map (congrHom e) = img11 AutPerm ∧
      s828BPrime (img11 AutPerm) (X.map (congrHom e)) = maskSub 11 mb4L9 ∧
      perfectCore (img11 AutPerm ⊓ stabSub (fixV (X.map (congrHom e)))) = img11 trQ ∧
      fixV (X.map (congrHom e)) = UT := by
  obtain ⟨e₀, he₀⟩ := cocode24_std h
  have hV : ∀ v : V, v ^ 2 = 1 := sq_eq_one_of_equiv e₀
  have hXc : Nat.card ↥X = 2 ^ 6 := hX ▸ B1.card_elemAbelian hXe
  have hfXc : Nat.card ↥(fixV X) = 2 ^ 3 := hfX ▸ card_eq_two_pow hV (fixV X)
  obtain ⟨g, hXU, hXcomm⟩ := fixV_comm_eq_UT he₀ hXc hfXc hXN (isElemAbelian2_iff.1 hXe)
  have hR : (rho11 AutPerm le_rfl).range.map (congrHom (rhoM24 g)) = img11 AutPerm :=
    (map_congrHom_self (⟨g, rfl⟩ : rhoM24 g ∈ (rho11 AutPerm le_rfl).range)).trans
      (range_rho11_eq_img11 AutPerm le_rfl)
  have hH : H.map (congrHom (twistEquiv e₀ rhoM24 g)) = img11 AutPerm :=
    (map_congrHom_trans e₀ (rhoM24 g) H).trans
      ((congrArg (fun K => K.map (congrHom (rhoM24 g))) he₀).trans hR)
  obtain ⟨hPS, -⟩ := lu_coc_std card_stab_UT_le
  have hP : perfectCore (img11 AutPerm ⊓ stabSub (fixV (X.map (congrHom (twistEquiv e₀ rhoM24 g))))) =
      img11 trQ :=
    (congrArg (fun U => perfectCore (img11 AutPerm ⊓ stabSub U)) hXU).trans hPS
  have e1 : s828BPrime (img11 AutPerm) (X.map (congrHom (twistEquiv e₀ rhoM24 g))) =
      commV (X.map (congrHom (twistEquiv e₀ rhoM24 g))) ⊔ commV (img11 trQ) ⊔ UT :=
    congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) rfl (congrArg commV hP)) hXU
  have hcomm : commV (X.map (congrHom (twistEquiv e₀ rhoM24 g))) ≤ commV (img11 trQ) ⊔ UT :=
    hXcomm.trans (le_of_eq std4_commV_sup.symm)
  exact ⟨twistEquiv e₀ rhoM24 g, hH,
    e1.trans ((sup_assoc _ _ _).trans ((sup_eq_right.2 hcomm).trans std4_commV_sup)), hP, hXU⟩

end CFSG.Quasithin.H13.Mat
