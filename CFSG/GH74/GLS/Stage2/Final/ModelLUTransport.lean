module

public import CFSG.GH74.GLS.Stage2.Final.ModelLayerTransport
public import CFSG.GH74.GLS.LU.Local.Defs
public import CFSG.LocalAnalysis.ComponentInitial.LocalComponents
public import CFSG.LieType.Universal.Unitary.Model
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.GH74.GLS.Basic
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.GH74.GLS.Stage2.Final.ModelLUT

open Subgroup CFSG CFSG.GH74.GLS CFSG.GH74.GLS.LU.Local

@[expose] def subEquiv {G H : Type*} [Group G] [Group H] (Φ : G ≃* H) (X : Subgroup G) :
    ↥X ≃* ↥(X.map Φ.toMonoidHom) := MulEquiv.subgroupMap Φ X

theorem subEquiv_apply {G H : Type*} [Group G] [Group H] (Φ : G ≃* H) (X : Subgroup G) (x : ↥X) :
    ((subEquiv Φ X x : ↥(X.map Φ.toMonoidHom)) : H) = Φ (x : G) := rfl

theorem subgroupOf_map_equiv {G H : Type*} [Group G] [Group H] (Φ : G ≃* H) (X A : Subgroup G) :
    (A.subgroupOf X).map (subEquiv Φ X).toMonoidHom =
      (A.map Φ.toMonoidHom).subgroupOf (X.map Φ.toMonoidHom) := by
  ext y
  rw [Subgroup.mem_map, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x : G), hx, rfl⟩
  · rintro ⟨a, ha, hay⟩
    obtain ⟨x', hx', hx'y⟩ := y.2
    have hax : a = x' := Φ.injective (hay.trans hx'y.symm)
    refine ⟨⟨a, hax ▸ hx'⟩, ha, ?_⟩
    apply Subtype.ext
    exact hay

theorem isPCompIn_map {G H : Type*} [Group G] [Group H] (p : ℕ) (Φ : G ≃* H) {X L : Subgroup G}
    (h : IsPCompIn p X L) : IsPCompIn p (X.map Φ.toMonoidHom) (L.map Φ.toMonoidHom) := by
  refine ⟨Subgroup.map_mono h.1, ?_⟩
  rw [← subgroupOf_map_equiv]
  exact CFSG.LocalAnalysis.ComponentInitial.isPComponent_map_of_isPComponent p _ h.2

theorem luComps_map {G H : Type} [Group G] [Group H] (Φ : G ≃* H) {q : ℕ} {z : G}
    {K₁ K₂ : Subgroup G} (h : LUComps G q z K₁ K₂) :
    LUComps H q (Φ z) (K₁.map Φ.toMonoidHom) (K₂.map Φ.toMonoidHom) := by
  have hC : ∀ (w : G), (Subgroup.centralizer ({w} : Set G)).map Φ.toMonoidHom =
      Subgroup.centralizer ({Φ w} : Set H) := fun w =>
    map_centralizer_singleton_eq Φ w
  have hcen : ∀ K : Subgroup G, (Subgroup.center ↥K).map K.subtype = Subgroup.zpowers z →
      (Subgroup.center ↥(K.map Φ.toMonoidHom)).map (K.map Φ.toMonoidHom).subtype =
        Subgroup.zpowers (Φ z) := by
    intro K hK
    let e : ↥K ≃* ↥(K.map Φ.toMonoidHom) := subEquiv Φ K
    have h1 : (Subgroup.center ↥(K.map Φ.toMonoidHom)) = (Subgroup.center ↥K).map e.toMonoidHom :=
      (ComponentClassification.OuterAutomorphisms.center_map_equiv e).symm
    rw [h1, Subgroup.map_map]
    have h2 : (K.map Φ.toMonoidHom).subtype.comp e.toMonoidHom = Φ.toMonoidHom.comp K.subtype := by
      ext x; rfl
    rw [h2, ← Subgroup.map_map, hK, MonoidHom.map_zpowers]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hcen K₁ h.cen₁, hcen K₂ h.cen₂⟩
  · have := Generic.BProg.B2.PuL4Inner.isCompIn_map_mulEquiv Φ h.comp₁
    rwa [hC] at this
  · have := Generic.BProg.B2.PuL4Inner.isCompIn_map_mulEquiv Φ h.comp₂
    rwa [hC] at this
  · intro heq
    exact h.ne (Subgroup.map_injective Φ.injective heq)
  · intro L hL
    have h1 := isPCompIn_map 2 Φ.symm hL
    have h2 : (Subgroup.centralizer ({Φ z} : Set H)).map Φ.symm.toMonoidHom =
        Subgroup.centralizer ({z} : Set G) := by
      rw [← hC z, map_symm_map_mulEquiv]
    rw [h2] at h1
    rcases h.only _ h1 with h3 | h3
    · left
      rw [← h3, map_symm_map']
    · right
      rw [← h3, map_symm_map']
  · exact hasSL2Model_of_equiv (subEquiv Φ K₁) h.sl₁
  · exact hasSL2Model_of_equiv (subEquiv Φ K₂) h.sl₂

end CFSG.GH74.GLS.Stage2.Final.ModelLUT
