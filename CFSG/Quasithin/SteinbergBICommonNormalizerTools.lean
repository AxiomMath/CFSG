module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms

public section

namespace CFSG.Quasithin.SteinbergBI

open Subgroup CFSG.ComponentClassification.OuterAutomorphisms
open scoped Pointwise

variable {G : Type*} [Group G]

@[expose] def restrictAction (Γ : Subgroup (MulAut G)) (D : Subgroup G)
    (h : ∀ α ∈ Γ, D.map α.toMonoidHom = D) : Γ →* MulAut D where
  toFun α := ((α : MulAut G).subgroupMap D).trans (MulEquiv.subgroupCongr (h α α.2))
  map_one' := MulEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := MulEquiv.ext fun _ => Subtype.ext rfl

theorem coe_restrictAction_apply (Γ : Subgroup (MulAut G)) (D : Subgroup G)
    (h : ∀ α ∈ Γ, D.map α.toMonoidHom = D) (α : Γ) (d : D) :
    ((restrictAction Γ D h α d : D) : G) = (α : MulAut G) d :=
  rfl

theorem map_eq_iff_forall {H : Subgroup G} {α : MulAut G} :
    H.map α.toMonoidHom = H ↔ ∀ x, α x ∈ H ↔ x ∈ H := by
  constructor
  · intro h x
    constructor
    · intro hx
      rw [← h] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      rwa [← α.injective hyx]
    · intro hx
      rw [← h]
      exact ⟨x, hx, rfl⟩
  · intro h
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (h y).2 hy
    · intro hx
      refine ⟨α.symm x, (h _).1 ?_, by simp⟩
      simpa using hx

end CFSG.Quasithin.SteinbergBI
