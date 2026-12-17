module

public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.GH74.GLS.IVK.Defs
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public section

namespace CFSG.GH74.GLS.C3.Layer1.Bk

open Subgroup CFSG CFSG.ABGLocalTools CFSG.GH74.GLS

section Transport

variable {A B : Type} [Group A] [Group B]

theorem congr_map_sup (θ : A ≃* B) (φ : MulAut A) :
    (((MulAut.conj : A →* MulAut A).range) ⊔ zpowers φ).map (MulAut.congr θ).toMonoidHom =
      (MulAut.conj : B →* MulAut B).range ⊔ zpowers (MulAut.congr θ φ) := by
  rw [Subgroup.map_sup, map_congr_inn, MonoidHom.map_zpowers]
  rfl

theorem isPGL2_congr {P : ℕ → Prop} (θ : A ≃* B) (φ : MulAut A)
    (h : IVK.IsPGL2 ↥((MulAut.conj : A →* MulAut A).range ⊔ zpowers φ) P) :
    IVK.IsPGL2 ↥((MulAut.conj : B →* MulAut B).range ⊔ zpowers (MulAut.congr θ φ)) P := by
  obtain ⟨F₀, hF, hfin, hP, ⟨e⟩⟩ := h
  refine ⟨F₀, hF, hfin, hP, ⟨?_⟩⟩
  have hmap := congr_map_sup θ φ
  exact ((MulEquiv.subgroupMap (MulAut.congr θ) _).trans (MulEquiv.subgroupCongr hmap)).symm.trans e

end Transport

section Zpowers

variable {G : Type} [Group G]

end Zpowers

end CFSG.GH74.GLS.C3.Layer1.Bk
