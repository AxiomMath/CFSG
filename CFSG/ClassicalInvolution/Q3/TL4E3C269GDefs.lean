module

public import CFSG.ClassicalInvolution.Q3.TL4InductDefs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.ClassicalInvolution.Q3.TL4

open CFSG CFSG.Open CFSG.ClassicalInvolution CFSG.Blueprint

@[expose] def E3C269L2 : Prop :=
  ∀ (X : Type) [Group X] [Finite X], IsSimpleGroup ↥(genFittingFStar X) →
    (genFittingFStar X).index ≤ 2 → ∀ p f : ℕ, p.Prime → p ≠ 2 → Even f →
      LieModel (FStarQuot X) .PSL 2 p f → ∀ ι : QuaternionGroup 2 →* X, Function.Injective ι →
        ∀ t s : X, ι (QuaternionGroup.a 2) = t → t ∈ genFittingFStar X → t * s = s * t →
          s ≠ t → (∃ g : X, s = g * t * g⁻¹) →
            Subgroup.centralizer ({t} : Set X) ⊔ Subgroup.centralizer ({s} : Set X) = ⊤

namespace E3C269G

variable {G P : Type*} [Group G] [Group P]

theorem sup_centralizer_eq_top_of_conj {t s c : G} (hc : c * t = t * c)
    (h : Subgroup.centralizer ({t} : Set G) ⊔
      Subgroup.centralizer ({c * s * c⁻¹} : Set G) = ⊤) :
    Subgroup.centralizer ({t} : Set G) ⊔ Subgroup.centralizer ({s} : Set G) = ⊤ := by
  have hct : MulAut.conj c t = t := by
    rw [MulAut.conj_apply, hc, mul_inv_cancel_right]
  have h' := sup_centralizer_eq_top_of_equiv (MulAut.conj c) (t := t) (s := s)
  rw [hct, MulAut.conj_apply] at h'
  exact h' h

end E3C269G

end CFSG.ClassicalInvolution.Q3.TL4
