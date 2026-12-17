module

public import CFSG.RankThree.PartOne.KLC.LayerData
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.RankThree.PartOne.KLC

open Subgroup CFSG CFSG.RankThree.PartOne
open CFSG.Assembly.LowTwoRank (StatedLieTag)
open CFSG.Blueprint (LieModel)

@[expose] def LayerConclusion (p : ℕ) {G : Type} [Group G] (α : MulAut G) (X : Subgroup G) :
    Prop :=
  (∃ D : Subgroup G, IsComponentOf X D) ∧
    (∀ D : Subgroup G, IsComponentOf X D → (∀ g ∈ D, α g ∈ D) →
      (∀ e ∈ D, ¬ ∀ g ∈ D, α g = e * g * e⁻¹) ∧
      (∃ (t' : StatedLieTag) (n' f' : ℕ), 1 ≤ f' ∧
        LieModel (↥D ⧸ Subgroup.center ↥D) t' n' 2 (p * f')) ∧
      ∃ t₁ ∈ D, α t₁ = t₁ ∧ ∃ t₂ ∈ D, α t₂ = t₂ ∧ (∃ k : ℕ, orderOf t₁ = 2 ^ k) ∧
        (∃ k : ℕ, orderOf t₂ = 2 ^ k) ∧ t₁ * t₂ ≠ t₂ * t₁) ∧
    ∀ g ∈ X, α g = g → (∃ k : ℕ, orderOf g = 2 ^ k) → g ∈ inSubgroup layer X

theorem LieLayerData.layerConclusion {G : Type} [Group G] [Finite G] {p : ℕ} {α : MulAut G}
    {X : Subgroup G} (h : LieLayerData p α X) : LayerConclusion p α X :=
  h.conclusion

variable {T T' : Type} [Group T] [Group T']

theorem map_inSubgroup_layer_mulEquiv' [Finite T] [Finite T'] (φ : T ≃* T') (X : Subgroup T) :
    (inSubgroup layer X).map φ.toMonoidHom = inSubgroup layer (X.map φ.toMonoidHom) := by
  rw [inSubgroup_layer_eq_sSup, inSubgroup_layer_eq_sSup]
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine sSup_le fun E hE => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    exact le_sSup (isComponentOf_map_mulEquiv φ hE)
  · refine sSup_le fun E' hE' => ?_
    have hE : IsComponentOf X (E'.map φ.symm.toMonoidHom) := by
      have h := isComponentOf_map_mulEquiv φ.symm hE'
      have hX : (X.map φ.toMonoidHom).map φ.symm.toMonoidHom = X := by
        rw [Subgroup.map_map]
        convert Subgroup.map_id X
        ext g
        simp
      rwa [hX] at h
    have hle : E'.map φ.symm.toMonoidHom ≤ sSup {E : Subgroup T | IsComponentOf X E} := le_sSup hE
    have h := Subgroup.map_mono (f := φ.toMonoidHom) hle
    rwa [Subgroup.map_map, show φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id T' from by
      ext; simp, Subgroup.map_id] at h

theorem LayerConclusion.of_mulEquiv [Finite T] [Finite T'] {p : ℕ} (φ : T ≃* T') (α : MulAut T)
    (X : Subgroup T) (h : LayerConclusion p (MulAut.congr φ α) (X.map φ.toMonoidHom)) :
    LayerConclusion p α X := by
  obtain ⟨hex, hall, hlay⟩ := h
  have hαφ : ∀ g : T, MulAut.congr φ α (φ g) = φ (α g) := fun g => by
    simp [MulAut.congr_apply]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨D', hD'⟩ := hex
    have h1 := isComponentOf_map_mulEquiv φ.symm hD'
    have hX : (X.map φ.toMonoidHom).map φ.symm.toMonoidHom = X := by
      rw [Subgroup.map_map]
      convert Subgroup.map_id X
      ext g
      simp
    rw [hX] at h1
    exact ⟨_, h1⟩
  · intro D hD hst
    have hD' := isComponentOf_map_mulEquiv φ hD
    have hst' : ∀ g' ∈ D.map φ.toMonoidHom, MulAut.congr φ α g' ∈ D.map φ.toMonoidHom := by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨α g, hst g hg, (hαφ g).symm⟩
    obtain ⟨hnon, ⟨t', n', f', hf', hmodel'⟩, t₁, ht₁, hα₁, t₂, ht₂, hα₂, ho₁, ho₂, hnc⟩ :=
      hall _ hD' hst'
    refine ⟨?_, ?_, ?_⟩
    · intro e he hcon
      apply hnon (φ e) ⟨e, he, rfl⟩
      rintro _ ⟨g, hg, rfl⟩
      change ((MulAut.congr φ) α) (φ g) = φ e * φ g * (φ e)⁻¹
      rw [hαφ g, hcon g hg, map_mul, map_mul, map_inv]
    · let e₁ : ↥D ≃* ↥(D.map φ.toMonoidHom) :=
        Subgroup.equivMapOfInjective D φ.toMonoidHom φ.injective
      let e₃ : ↥D ⧸ Subgroup.center ↥D ≃* ↥(D.map φ.toMonoidHom) ⧸
          Subgroup.center ↥(D.map φ.toMonoidHom) :=
        QuotientGroup.congr (Subgroup.center ↥D) (Subgroup.center ↥(D.map φ.toMonoidHom)) e₁
          (Subgroup.map_center_eq e₁)
      exact ⟨t', n', f', hf', Blueprint.LieModel.of_mulEquiv e₃.symm hmodel'⟩
    · obtain ⟨u₁, hu₁, rfl⟩ := ht₁
      obtain ⟨u₂, hu₂, rfl⟩ := ht₂
      refine ⟨u₁, hu₁, φ.injective ?_, u₂, hu₂, φ.injective ?_, ?_, ?_, ?_⟩
      · rw [← hαφ u₁]
        exact hα₁
      · rw [← hαφ u₂]
        exact hα₂
      · obtain ⟨k, hk⟩ := ho₁
        exact ⟨k, by rwa [MulEquiv.coe_toMonoidHom, MulEquiv.orderOf_eq] at hk⟩
      · obtain ⟨k, hk⟩ := ho₂
        exact ⟨k, by rwa [MulEquiv.coe_toMonoidHom, MulEquiv.orderOf_eq] at hk⟩
      · intro hcomm
        apply hnc
        change φ u₁ * φ u₂ = φ u₂ * φ u₁
        rw [← map_mul, ← map_mul, hcomm]
  · intro g hg hαg hgo
    have h1 : φ g ∈ X.map φ.toMonoidHom := ⟨g, hg, rfl⟩
    have h2 := hlay (φ g) h1 (by rw [hαφ, hαg]) (by
      obtain ⟨k, hk⟩ := hgo
      exact ⟨k, by rwa [MulEquiv.orderOf_eq]⟩)
    rw [← map_inSubgroup_layer_mulEquiv'] at h2
    obtain ⟨g₀, hg₀, hg₀g⟩ := h2
    have : g₀ = g := φ.injective hg₀g
    rwa [this] at hg₀

theorem LieLayerData.conclusion_of_mulEquiv [Finite T] [Finite T'] {p : ℕ} (φ : T ≃* T')
    (α : MulAut T) (x : T)
    (h : LieLayerData p (MulAut.congr φ α) (Subgroup.centralizer ({φ x} : Set T'))) :
    LayerConclusion p α (Subgroup.centralizer ({x} : Set T)) := by
  refine LayerConclusion.of_mulEquiv φ α _ ?_
  rw [lmap_centralizer]
  exact h.layerConclusion

end CFSG.RankThree.PartOne.KLC
