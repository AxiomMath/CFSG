module

public import CFSG.SignalizerFunctorTheorem.McBride.Near.Sec2.Defs
import CFSG.SignalizerFunctorTheorem.McBride.Near.Sec2.Thm211
import CFSG.SignalizerFunctorTheorem.McBride.Near.Sec3.Invariance

namespace CFSG.SignalizerFunctorTheorem.McBride.Near.Thm33b
universe u
variable {Γ : Type u} [Group Γ] [Finite Γ] {p : ℕ} {A : Subgroup Γ} {X : Subgroup Γ}

public theorem isGreatest_scalJoin
    (h : NearAsolvAction p A X) :
    IsGreatest {Z : Subgroup Γ | Z ≤ X ∧ Admits (cenIn X (A : Set Γ) ⊔ A) Z ∧
      Group.IsSolvable ↥Z} (scalJoin X A (cenIn X (A : Set Γ))) := by
  have hD : cenIn X (A : Set Γ) ≤ X := inf_le_left
  have hXadm : Admits (cenIn X (A : Set Γ) ⊔ A) X :=
    sup_le (hD.trans Subgroup.le_normalizer) h.admits
  have hXD : X ⊓ cenIn X (A : Set Γ) = cenIn X (A : Set Γ) := inf_eq_right.mpr hD
  refine ⟨⟨Thm211.scalJoin_le_left X A _, ?_, (thm211b h le_rfl hXadm).2⟩, ?_⟩
  · unfold scalJoin
    refine Admits.iSup fun S => Admits.iSup fun hS => ?_
    have := hS.2.1
    rwa [hXD] at this
  · rintro Z ⟨hZX, hZadm, hZs⟩
    exact Thm211.le_scalJoin ⟨hZX, by rwa [hXD], hZs⟩

end CFSG.SignalizerFunctorTheorem.McBride.Near.Thm33b
