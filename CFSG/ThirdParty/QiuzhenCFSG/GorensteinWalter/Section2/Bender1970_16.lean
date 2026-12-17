module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.Bender1970API
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.ControlCore
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.Bender1970_18
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.FStarSubnormal
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
import Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.Algebra.Pointwise.Stabilizer
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.GroupAction.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Shared.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs_2

namespace CFSG
end CFSG
open CFSG

/-!
# Bender (1970) Statement 1.6

This module proves `bender1970_1_6_maximalSubgroups_pGroups` (Bender [1],
Statement 1.6): if `A` and `B` are distinct maximal subgroups of a simple
group `G` with `F*(A) ≤ B` and `F*(B) ≤ A`, then both generalized Fitting
subgroups are `p`-groups for one common prime `p`.

The route follows Kurzweil--Stellmacher 10.1.4 (primitive pairs):

1. `F*(A)` and `F*(B)` are normal subgroups of `A ⊓ B`, and each is
   contained in `F*(A ⊓ B)`.
2. Every component of `A` is a component of `A ⊓ B`; by the
   component--subnormal dichotomy it is contained in `F*(B)`, hence is a
   component of `B`.  Symmetrically `E(A) = E(B)`, and primitivity
   (maximality in a simple group) forces this common layer to be trivial.
3. With trivial layers, `F*(A) = F(A)` and `F*(B) = F(B)`, the prime
   divisors agree, and Thompson's lemma (Statement 1.1) eliminates the
   `p'`-parts.
-/

noncomputable section

open scoped Pointwise commutatorElement

namespace CFSG.GorensteinWalter

universe u

/-! ## Component descent infrastructure -/

/-- A component of `A` which is contained in `H ≤ A` is a component of `H`. -/
public theorem isComponentOf_subgroupOf_of_isComponentOf
    {G : Type u} [Group G] {A H E : Subgroup G}
    (hE : IsComponentOf E A) (hEH : E ≤ H) (hHA : H ≤ A) :
    IsComponentOf (E.subgroupOf H) (⊤ : Subgroup H) := by
  have hE0 : IsComponentOf (E.subgroupOf A) (⊤ : Subgroup (↥A)) :=
    ⟨le_top, hE.2.1.subgroupOf,
      isQuasisimple_mulEquiv (Subgroup.subgroupOfEquivOfLe hE.1).symm hE.2.2⟩
  let HA : Subgroup (↥A) := H.subgroupOf A
  let e : HA ≃* H := Subgroup.subgroupOfEquivOfLe hHA
  have hE0HA : IsComponentOf ((E.subgroupOf A).subgroupOf HA) (⊤ : Subgroup (↥HA)) := by
    apply isComponentOf_subgroupOf_local (G := ↥A) hE0
    intro x hx
    rw [Subgroup.mem_subgroupOf]
    rw [Subgroup.mem_subgroupOf] at hx
    exact hEH hx
  have hmap : ((E.subgroupOf A).subgroupOf HA).map e.toMonoidHom = E.subgroupOf H :=
    map_subgroupOf_subgroupOf_eq hEH hHA
  -- transport the component of `HA` through `e`
  have hEcompH : IsComponentOf (((E.subgroupOf A).subgroupOf HA).map e.toMonoidHom)
      (⊤ : Subgroup H) := by
    refine ⟨le_top, ?_, ?_⟩
    · have hsub0 : (((E.subgroupOf A).subgroupOf HA).subgroupOf
          (⊤ : Subgroup (↥HA))).map (⊤ : Subgroup (↥HA)).subtype = (E.subgroupOf A).subgroupOf HA :=
        Subgroup.map_subgroupOf_eq_of_le
          (le_top : (E.subgroupOf A).subgroupOf HA ≤ (⊤ : Subgroup (↥HA)))
      have hKsnHA : ((E.subgroupOf A).subgroupOf HA).IsSubnormal := by
        have hmap := hE0HA.2.1.map (f := (⊤ : Subgroup (↥HA)).subtype)
          (by intro x; exact ⟨⟨x, trivial⟩, rfl⟩)
        rwa [hsub0] at hmap
      have hsub : (((E.subgroupOf A).subgroupOf HA).map e.toMonoidHom).IsSubnormal :=
        hKsnHA.map (f := e.toMonoidHom) e.surjective
      exact hsub.subgroupOf
    · exact isQuasisimple_mulEquiv
        (Subgroup.equivMapOfInjective ((E.subgroupOf A).subgroupOf HA)
          e.toMonoidHom e.injective) hE0HA.2.2
  rwa [hmap] at hEcompH

/-- A component centralizes any nilpotent subgroup it normalizes. -/
private theorem component_centralizes_normalized_nilpotent
    {G : Type u} [Group G] [Finite G]
    {A E S : Subgroup G} (hE : IsComponentOf E A)
    (hEN : E ≤ Subgroup.normalizer (S : Set G))
    (hSA : S ≤ A)
    (hS : Group.IsNilpotent S) :
    ⁅E, S⁆ = ⊥ := by
  let H : Subgroup G := E ⊔ S
  have hEH : E ≤ H := le_sup_left
  have hSH : S ≤ H := le_sup_right
  have hHA : H ≤ A := sup_le hE.1 hSA
  let HA : Subgroup (↥A) := H.subgroupOf A
  let SA : Subgroup (↥A) := S.subgroupOf A
  let K1 : Subgroup (↥HA) := (E.subgroupOf A).subgroupOf HA
  let S1 : Subgroup (↥HA) := SA.subgroupOf HA
  let e : HA ≃* H := Subgroup.subgroupOfEquivOfLe hHA
  have hE0 : IsComponentOf (E.subgroupOf A) (⊤ : Subgroup (↥A)) :=
    ⟨le_top, hE.2.1.subgroupOf,
      isQuasisimple_mulEquiv (Subgroup.subgroupOfEquivOfLe hE.1).symm hE.2.2⟩
  have hE0HA : IsComponentOf K1 (⊤ : Subgroup (↥HA)) := by
    apply isComponentOf_subgroupOf_local (G := ↥A) hE0
    intro x hx
    rw [Subgroup.mem_subgroupOf]
    rw [Subgroup.mem_subgroupOf] at hx
    exact hEH hx
  have hHleN : H ≤ Subgroup.normalizer (S : Set G) := sup_le hEN S.le_normalizer
  have hHAleN : HA ≤ Subgroup.normalizer (SA : Set (↥A)) :=
    subgroup_normalizer_of_le_normalizer hHleN
  have hS1normal : S1.Normal := by
    exact Subgroup.normal_subgroupOf_of_le_normalizer (H := HA) (N := SA) hHAleN
  rcases component_le_or_commutator_eq_bot (G := (↥HA)) hE0HA hS1normal.isSubnormal with
    hle | hcomm
  · exfalso
    have hK1map : K1.map e.toMonoidHom = E.subgroupOf H :=
      map_subgroupOf_subgroupOf_eq hEH hHA
    have hS1map : S1.map e.toMonoidHom = S.subgroupOf H :=
      map_subgroupOf_subgroupOf_eq hSH hHA
    have hmaple : K1.map e.toMonoidHom ≤ S1.map e.toMonoidHom :=
      Subgroup.map_mono (f := e.toMonoidHom) hle
    have hES : E ≤ S := by
      rw [hK1map, hS1map] at hmaple
      exact (CFSG.subgroupOf_le_subgroupOf_iff_of_le hEH hSH).mp hmaple
    have hEnil : Group.IsNilpotent E := by
      have hrc : ∃ n, S.lowerCentralSeries n = ⊥ :=
        (Subgroup.isNilpotent_iff_lowerCentralSeries (S := S)).mp hS
      rcases hrc with ⟨n, hSbot⟩
      have hEm : E.lowerCentralSeries n ≤ S.lowerCentralSeries n :=
        Subgroup.lowerCentralSeries_mono (n := n) hES
      have hEbot : E.lowerCentralSeries n = ⊥ := by
        rw [hSbot] at hEm
        exact le_bot_iff.mp hEm
      exact (Subgroup.isNilpotent_iff_lowerCentralSeries (S := E)).mpr ⟨n, hEbot⟩
    exact not_isNilpotent_of_isQuasisimple E hE.2.2 hEnil
  · have hK1map : K1.map e.toMonoidHom = E.subgroupOf H :=
      map_subgroupOf_subgroupOf_eq hEH hHA
    have hS1map : S1.map e.toMonoidHom = S.subgroupOf H :=
      map_subgroupOf_subgroupOf_eq hSH hHA
    have hmapcomm : (⁅K1, S1⁆).map e.toMonoidHom = ⊥ := by
      rw [hcomm]
      exact Subgroup.map_bot e.toMonoidHom
    have hcommH : ⁅K1.map e.toMonoidHom, S1.map e.toMonoidHom⁆ = ⊥ := by
      rw [← Subgroup.map_commutator (H₁ := K1) (H₂ := S1) (f := e.toMonoidHom)]
      exact hmapcomm
    have hcomm' : ⁅E.subgroupOf H, S.subgroupOf H⁆ = ⊥ := by
      rw [hK1map, hS1map] at hcommH
      exact hcommH
    exact (fstar_commutator_subgroupOf_eq_bot_iff_of_le hEH hSH).mp hcomm'

/-- The layer of `N` is contained in the layer of any supergroup in which
`N` is normal. -/
private theorem componentLayerOf_le_of_isNormalIn
    {G : Type u} [Group G] [Finite G]
    {L N : Subgroup G} (hNL : N ≤ L) (hN : IsNormalIn N L) :
    componentLayerOf N ≤ componentLayerOf L := by
  rw [componentLayerOf, componentLayerOf]
  apply sSup_le
  intro E hE
  refine le_sSup (s := {E' : Subgroup G | IsComponentOf E' L}) ?_
  exact ⟨hE.1.trans hNL,
    isSubnormal_of_isNormalIn_subgroup hNL hN hE.1 hE.2.1, hE.2.2⟩

/-! ## Characteristic/normal layer facts -/

/-- `E(A) ≤ A`. -/
private theorem componentLayerOf_le {G : Type u} [Group G] (A : Subgroup G) :
    componentLayerOf A ≤ A := by
  rw [componentLayerOf]
  exact sSup_le (fun E hE => hE.1)

/-- The center of a subgroup is characteristic. -/
private instance center_characteristic {G : Type u} [Group G] (H : Subgroup G) :
    (Subgroup.center H).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro e
  exact map_center_eq_center_of_mulEquiv e

/-- The center of the layer lies in the Fitting subgroup. -/
private theorem center_layer_le_fitting {G : Type u} [Group G] [Finite G]
    (B : Subgroup G) :
    (Subgroup.center (componentLayerOf B)).map (componentLayerOf B).subtype ≤
      fittingSubgroupOf B := by
  let E : Subgroup G := componentLayerOf B
  let C : Subgroup (↥E) := Subgroup.center E
  have hCE : C.map E.subtype ≤ E := Subgroup.map_subtype_le (H := E) C
  have hCnormalB : IsNormalIn (C.map E.subtype) B := by
    refine ⟨hCE.trans (componentLayerOf_le B), ?_⟩
    intro b hb x hx
    rcases Subgroup.mem_map.mp hx with ⟨c, hc, rfl⟩
    -- `b * c * b⁻¹` lies in `E`; then show it is central in `E`.
    have hcE : (c : G) ∈ E := c.2
    have hbE : b * (c : G) * b⁻¹ ∈ E := (componentLayerOf_isNormalIn B).2 b hb (c : G) hcE
    refine Subgroup.mem_map.mpr ⟨⟨b * (c : G) * b⁻¹, hbE⟩, ?_, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro e'
    -- centralizer calculation inside `E`
    have hc_center : ∀ e : ↥E, c * e = e * c :=
      fun e => ((Subgroup.mem_center_iff.mp hc e)).symm
    have hbEinv : b⁻¹ * (e' : G) * b ∈ E :=
      by
        have h := (componentLayerOf_isNormalIn B).2 b⁻¹ (B.inv_mem hb) (e' : G) e'.2
        simpa [mul_assoc] using h
    have hcomm : b * (c : G) * b⁻¹ * (e' : G) = (e' : G) * (b * (c : G) * b⁻¹) := by
      calc
        b * (c : G) * b⁻¹ * (e' : G) = b * (c * (b⁻¹ * (e' : G) * b)) * b⁻¹ := by group
        _ = b * ((b⁻¹ * (e' : G) * b) * c) * b⁻¹ := by
          have hcE' : (c : G) * (b⁻¹ * (e' : G) * b) =
              (b⁻¹ * (e' : G) * b) * (c : G) := by
            exact congrArg Subtype.val (hc_center ⟨b⁻¹ * (e' : G) * b, hbEinv⟩)
          rw [hcE']
        _ = (e' : G) * (b * (c : G) * b⁻¹) := by group
    apply Subtype.ext
    exact hcomm.symm
  have hCnil : Group.IsNilpotent (C.map E.subtype) := by
    have : IsMulCommutative C := Subgroup.center.isMulCommutative (G := ↥E)
    have hlc : (⊤ : Subgroup C).lowerCentralSeries 1 = ⊥ :=
      (Subgroup.lowerCentralSeries_one_eq_bot_iff (G := C)).2 inferInstance
    have hCnil' : Group.IsNilpotent C :=
      (Subgroup.nilpotent_iff_lowerCentralSeries (G := C)).mpr ⟨1, hlc⟩
    let e : C ≃* C.map E.subtype :=
      Subgroup.equivMapOfInjective C E.subtype E.subtype_injective
    have : Group.IsNilpotent C := hCnil'
    exact Group.nilpotent_of_mulEquiv e
  exact le_fittingSubgroupOf_of_isNormalIn_nilpotent
    (hCE.trans (componentLayerOf_le B)) hCnormalB hCnil

/-- The centralizer of `F*(B)` inside `F*(B)` lies in the center of `F(B)`. -/
private theorem centralizer_self_le_fitting_center {G : Type u} [Group G] [Finite G]
    (B : Subgroup G) :
    generalizedFittingSubgroupOf B ⊓
        Subgroup.centralizer ((generalizedFittingSubgroupOf B : Set G)) ≤
      (Subgroup.center (fittingSubgroupOf B)).map (fittingSubgroupOf B).subtype := by
  intro x hx
  let F : Subgroup G := fittingSubgroupOf B
  let E : Subgroup G := componentLayerOf B
  have hxX : x ∈ F ⊔ E := by
    simpa [F, E, generalizedFittingSubgroupOf] using hx.1
  have hxC : x ∈ Subgroup.centralizer ((F ⊔ E : Subgroup G) : Set G) := by
    simpa [F, E, generalizedFittingSubgroupOf] using hx.2
  have hEF : E ≤ Subgroup.centralizer (F : Set G) := by
    rw [← Subgroup.commutator_eq_bot_iff_le_centralizer]
    simpa [F, E] using layer_centralizes_fitting B
  rcases mem_sup_decompose_of_centralizes hxX hEF with ⟨f, hf, e, he, hxeq⟩
  have hxC' : f * e ∈ Subgroup.centralizer ((F ⊔ E : Subgroup G) : Set G) :=
    hxeq ▸ hxC
  have hxFsub : (F : Set G) ⊆ (F ⊔ E : Subgroup G).1 := by
    intro y hy
    exact (le_sup_left : F ≤ F ⊔ E) hy
  have hxEsub : (E : Set G) ⊆ (F ⊔ E : Subgroup G).1 := by
    intro y hy
    exact (le_sup_right : E ≤ F ⊔ E) hy
  have hx_cent_F : f * e ∈ Subgroup.centralizer (F : Set G) :=
    (Subgroup.centralizer_le hxFsub) hxC'
  have hx_cent_E : f * e ∈ Subgroup.centralizer (E : Set G) :=
    (Subgroup.centralizer_le hxEsub) hxC'
  have hFE : F ≤ Subgroup.centralizer (E : Set G) := by
    rw [← Subgroup.commutator_eq_bot_iff_le_centralizer]
    rw [Subgroup.commutator_comm]
    simpa [F, E] using layer_centralizes_fitting B
  have hf_cent_E : f ∈ Subgroup.centralizer (E : Set G) := hFE hf
  have he_cent_E : e ∈ Subgroup.centralizer (E : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hxy : (f * e) * y = y * (f * e) :=
      ((Subgroup.mem_centralizer_iff.mp hx_cent_E y hy)).symm
    have hfy : f * y = y * f :=
      ((Subgroup.mem_centralizer_iff.mp hf_cent_E y hy)).symm
    have hconj_y : f⁻¹ * y * f = y := by
      calc
        f⁻¹ * y * f = f⁻¹ * (y * f) := by group
        _ = f⁻¹ * (f * y) := by rw [hfy]
        _ = y := by group
    calc
      y * e = (f⁻¹ * y * f) * e := by simp [hconj_y]
      _ = f⁻¹ * (y * (f * e)) := by group
      _ = f⁻¹ * ((f * e) * y) := by rw [hxy]
      _ = e * y := by group
  have he_center : (⟨e, he⟩ : ↥E) ∈ Subgroup.center E := by
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    exact ((Subgroup.mem_centralizer_iff.mp he_cent_E (y : G) y.2))
  have heF : e ∈ F := by
    exact (center_layer_le_fitting B) (Subgroup.mem_map.mpr ⟨⟨e, he⟩, he_center, rfl⟩)
  have hxF' : f * e ∈ F := F.mul_mem hf heF
  have hxF : x ∈ F := hxeq.symm ▸ hxF'
  have hx_center : (⟨x, hxF⟩ : ↥F) ∈ Subgroup.center F := by
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    have hxG : (f * e : G) = (x : G) := hxeq.symm
    exact hxG ▸ (Subgroup.mem_centralizer_iff.mp hx_cent_F (y : G) y.2)
  exact Subgroup.mem_map.mpr ⟨⟨x, hxF⟩, hx_center, rfl⟩

private theorem map_generalizedFittingSubgroupOf_top_subtype_early
    {G : Type u} [Group G] [Finite G] (B : Subgroup G) :
    (generalizedFittingSubgroupOf (⊤ : Subgroup (↥B))).map B.subtype =
      generalizedFittingSubgroupOf B := by
  rw [generalizedFittingSubgroupOf, generalizedFittingSubgroupOf, Subgroup.map_sup]
  rw [componentLayer_top_map_eq_componentLayerOf_early B]
  have : Finite (↥(⊤ : Subgroup (↥B))) :=
    Finite.of_equiv (↥B) (Subgroup.topEquiv (G := ↥B)).toEquiv.symm
  change Subgroup.map B.subtype ((fittingSubgroup (↥(⊤ : Subgroup (↥B)))).map
      (⊤ : Subgroup (↥B)).subtype) ⊔ componentLayerOf B =
    Subgroup.map B.subtype (fittingSubgroup (↥B)) ⊔ componentLayerOf B
  have hTopSubtype :
      (⊤ : Subgroup (↥B)).subtype =
        (Subgroup.topEquiv (G := ↥B)).toMonoidHom := by
    ext x
    rfl
  rw [hTopSubtype]
  rw [map_fittingSubgroup_of_mulEquiv (Subgroup.topEquiv (G := ↥B))]

/-- The generalized Fitting subgroup of `B` is self-centralizing inside
`B`, expressed in the ambient group. -/
public theorem centralizer_intersection_fstar_le_fstar
    {G : Type u} [Group G] [Finite G] (B : Subgroup G) :
    Subgroup.centralizer ((generalizedFittingSubgroupOf B : Set G)) ⊓ B ≤
      generalizedFittingSubgroupOf B := by
  let Y : Subgroup (↥B) := generalizedFittingSubgroupOf (⊤ : Subgroup (↥B))
  have hYcent : Subgroup.centralizer (Y : Set (↥B)) ≤ Y :=
    fstar_self_centralizing (G := ↥B)
  intro x hx
  rcases hx with ⟨hxC, hxB⟩
  let b : ↥B := ⟨x, hxB⟩
  have hbcent : b ∈ Subgroup.centralizer (Y : Set (↥B)) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hyG : (y : G) ∈ generalizedFittingSubgroupOf B := by
      rw [← map_generalizedFittingSubgroupOf_top_subtype_early B]
      exact Subgroup.mem_map.mpr ⟨y, hy, rfl⟩
    have hxy := (Subgroup.mem_centralizer_iff.mp hxC) (y : G) hyG
    apply Subtype.ext
    exact hxy
  have hbY : b ∈ Y := hYcent hbcent
  have hxY : x ∈ Y.map B.subtype :=
    Subgroup.mem_map.mpr ⟨b, hbY, rfl⟩
  rwa [map_generalizedFittingSubgroupOf_top_subtype_early B] at hxY

/-- A perfect subgroup centralizing `F*(B)` is trivial; a component cannot
centralize it. -/
private theorem component_centralizes_Fstar_contradiction
    {G : Type u} [Group G] [Finite G]
    {B K : Subgroup G} (hK : IsQuasisimple K) (hKB : K ≤ B)
    (hKcent : ⁅K, generalizedFittingSubgroupOf B⁆ = ⊥) :
    False := by
  have hKleC : K ≤ Subgroup.centralizer ((generalizedFittingSubgroupOf B : Set G)) := by
    rw [← Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact hKcent
  have hKleFstar : K ≤ generalizedFittingSubgroupOf B := by
    intro k hk
    exact centralizer_intersection_fstar_le_fstar B ⟨hKleC hk, hKB hk⟩
  have hKleZ : K ≤
      (Subgroup.center (fittingSubgroupOf B)).map (fittingSubgroupOf B).subtype := by
    intro k hk
    exact (centralizer_self_le_fitting_center B) ⟨hKleFstar hk, hKleC hk⟩
  have hKcomm : IsMulCommutative K := by
    refine IsMulCommutative.of_comm (M := K) ?_
    intro a b
    apply Subtype.ext
    have ha : (a : G) ∈ (Subgroup.center (fittingSubgroupOf B)).map
        (fittingSubgroupOf B).subtype := hKleZ a.2
    have hb : (b : G) ∈ (Subgroup.center (fittingSubgroupOf B)).map
        (fittingSubgroupOf B).subtype := hKleZ b.2
    rcases Subgroup.mem_map.mp ha with ⟨za, hza, hza_eq⟩
    rcases Subgroup.mem_map.mp hb with ⟨zb, hzb, hzb_eq⟩
    have hzaG : (za : G) = (a : G) := hza_eq
    have hzbG : (zb : G) = (b : G) := hzb_eq
    have hz : (za : ↥(fittingSubgroupOf B)) * (zb : ↥(fittingSubgroupOf B)) =
        (zb : ↥(fittingSubgroupOf B)) * (za : ↥(fittingSubgroupOf B)) :=
      ((Subgroup.mem_center_iff.mp hza (zb : ↥(fittingSubgroupOf B)))).symm
    have hzG : (za : G) * (zb : G) = (zb : G) * (za : G) := congrArg Subtype.val hz
    calc
      (a : G) * (b : G) = (za : G) * (zb : G) := by rw [hzaG, hzbG]
      _ = (zb : G) * (za : G) := hzG
      _ = (b : G) * (a : G) := by rw [hzaG, hzbG]
  have : Nontrivial K := hK.1
  have : Group.IsPerfect K := (Group.isPerfect_def).2 hK.2.1
  exact Group.IsPerfect.not_isMulCommutative (G := K) hKcomm

/-- A component cannot centralize both the Fitting and the layer of `B`. -/
private theorem component_centralizes_Fstar_of_commute_E
    {G : Type u} [Group G] [Finite G]
    {B K : Subgroup G} (hK : IsQuasisimple K) (hKB : K ≤ B)
    (hKF : ⁅K, fittingSubgroupOf B⁆ = ⊥)
    (hKE : ⁅K, componentLayerOf B⁆ = ⊥) :
    False := by
  have hKFc : K ≤ Subgroup.centralizer ((fittingSubgroupOf B : Set G)) :=
    (Subgroup.commutator_eq_bot_iff_le_centralizer).mp hKF
  have hKEc : K ≤ Subgroup.centralizer ((componentLayerOf B : Set G)) :=
    (Subgroup.commutator_eq_bot_iff_le_centralizer).mp hKE
  have hKsup : K ≤ Subgroup.centralizer
      ((fittingSubgroupOf B ⊔ componentLayerOf B : Subgroup G) : Set G) :=
    Subgroup.le_centralizer_sup_of_le_centralizers hKFc hKEc
  have hcomm : ⁅K, generalizedFittingSubgroupOf B⁆ = ⊥ := by
    apply (Subgroup.commutator_eq_bot_iff_le_centralizer).mpr
    simpa [generalizedFittingSubgroupOf] using hKsup
  exact component_centralizes_Fstar_contradiction hK hKB hcomm

/-- Every component of `A` is subnormal in the layer `E(A)`. -/
private theorem component_subnormal_in_layer
    {G : Type u} [Group G] [Finite G] {A E : Subgroup G} (hE : IsComponentOf E A) :
    (E.subgroupOf (componentLayerOf A)).IsSubnormal := by
  have hE0 : IsComponentOf (E.subgroupOf A) (⊤ : Subgroup (↥A)) :=
    fstar_isComponentOf_subgroupOf_top hE
  have hEAlayer : componentLayerOf A ≤ Subgroup.normalizer (E : Set G) := by
    rw [componentLayerOf]
    refine sSup_le ?_
    intro F hF
    by_cases hFE : F = E
    · rw [hFE]
      exact E.le_normalizer
    · have hF0 : IsComponentOf (F.subgroupOf A) (⊤ : Subgroup (↥A)) :=
        fstar_isComponentOf_subgroupOf_top hF
      have hne0 : E.subgroupOf A ≠ F.subgroupOf A := by
        intro h
        have hinf : E ⊓ A = F ⊓ A := (Subgroup.subgroupOf_inj (H₁ := E) (H₂ := F) (K := A)).mp h
        have hEinf : E ⊓ A = E := inf_eq_left.mpr hE.1
        have hFinf : F ⊓ A = F := inf_eq_left.mpr hF.1
        have hEF : E = F := by
          rw [hEinf, hFinf] at hinf
          exact hinf
        exact hFE hEF.symm
      have hcommA : ⁅E.subgroupOf A, F.subgroupOf A⁆ = ⊥ :=
        component_commute_of_ne (G := ↥A) hE0 hF0 hne0
      have hcommG : ⁅E, F⁆ = ⊥ :=
        (fstar_commutator_subgroupOf_eq_bot_iff_of_le hE.1 hF.1).mp hcommA
      have hFcent : F ≤ Subgroup.centralizer (E : Set G) := by
        rw [← Subgroup.commutator_eq_bot_iff_le_centralizer]
        rw [Subgroup.commutator_comm]
        exact hcommG
      exact (hFcent.trans (Subgroup.centralizer_le_normalizer (E : Set G)))
  have hE_normal : (E.subgroupOf (componentLayerOf A)).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer (H := componentLayerOf A) (N := E) hEAlayer
  exact hE_normal.isSubnormal

/-- A component of `A` is a component of every subgroup `L` with
`F*(A) ≤ L ≤ A`. -/
private theorem isComponentOf_of_fstar_le
    {G : Type u} [Group G] [Finite G]
    {L A K : Subgroup G} (hK : IsComponentOf K A)
    (hFL : generalizedFittingSubgroupOf A ≤ L) (hLA : L ≤ A) :
    IsComponentOf K L := by
  have hKleEA : K ≤ componentLayerOf A :=
    le_sSup (s := {E' : Subgroup G | IsComponentOf E' A}) (a := K) hK
  have hKleL : K ≤ L :=
    hKleEA.trans ((le_sup_right : componentLayerOf A ≤ generalizedFittingSubgroupOf A).trans hFL)
  have hEAL : componentLayerOf A ≤ L :=
    (le_sup_right : componentLayerOf A ≤ generalizedFittingSubgroupOf A).trans hFL
  have hEAnormL : IsNormalIn (componentLayerOf A) L := by
    refine ⟨hEAL, ?_⟩
    intro l hl e he
    exact (componentLayerOf_isNormalIn A).2 l (hLA hl) e he
  exact ⟨hKleL,
    isSubnormal_of_isNormalIn_subgroup hEAL hEAnormL hKleEA (component_subnormal_in_layer hK),
    hK.2.2⟩

/-- The component--subnormal dichotomy transported to ambient subgroups:
if `K` is a component of `L` and `N` is normal in `L`, then `K ≤ N` or
`⁅K,N⁆ = ⊥`. -/
private theorem component_le_of_normal_dichotomy
    {G : Type u} [Group G] [Finite G]
    {L N K : Subgroup G} (hK : IsComponentOf K L)
    (hNL : N ≤ L) (hN : IsNormalIn N L) :
    K ≤ N ∨ ⁅K, N⁆ = ⊥ := by
  have hKtopL : IsComponentOf (K.subgroupOf L) (⊤ : Subgroup (↥L)) :=
    fstar_isComponentOf_subgroupOf_top hK
  let N' : Subgroup (↥L) := N.subgroupOf L
  have hN'norm : N'.Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer (H := L) (N := N)
      (le_normalizer_of_isNormalIn_local hN)
  rcases component_le_or_commutator_eq_bot (G := (↥L)) hKtopL hN'norm.isSubnormal with
    hle | hcomm
  · left
    exact (CFSG.subgroupOf_le_subgroupOf_iff_of_le hK.1 hNL).mp hle
  · right
    exact (fstar_commutator_subgroupOf_eq_bot_iff_of_le hK.1 hNL).mp hcomm

/-- Under mutual `F*` containments, every component of `A` lies in the
layer of `B`. -/
private theorem component_le_layer_of_fstar_contained
    {G : Type u} [Group G] [Finite G]
    {A B K : Subgroup G} (hK : IsComponentOf K A)
    (hFAB : generalizedFittingSubgroupOf A ≤ B)
    (hFBA : generalizedFittingSubgroupOf B ≤ A) :
    K ≤ componentLayerOf B := by
  let L : Subgroup G := A ⊓ B
  have hFL : generalizedFittingSubgroupOf A ≤ L := by
    exact le_inf (generalizedFittingSubgroupOf_le A) hFAB
  have hLA : L ≤ A := inf_le_left
  have hFLB : generalizedFittingSubgroupOf B ≤ L := by
    exact le_inf hFBA (generalizedFittingSubgroupOf_le B)
  have hLB : L ≤ B := inf_le_right
  have hKcompL : IsComponentOf K L := isComponentOf_of_fstar_le hK hFL hLA
  have hKleL : K ≤ L := hKcompL.1
  have hKleB : K ≤ B := hKleL.trans hLB
  have hFBLnorm : IsNormalIn (generalizedFittingSubgroupOf B) L := by
    refine ⟨hFLB, ?_⟩
    intro l hl x hx
    exact (generalizedFittingSubgroupOf_isNormalIn B).2 l (hLB hl) x hx
  have hKleFstar : K ≤ generalizedFittingSubgroupOf B := by
    rcases component_le_of_normal_dichotomy hKcompL hFLB hFBLnorm with hle | hcomm
    · exact hle
    · exfalso
      exact component_centralizes_Fstar_contradiction hK.2.2 hKleB hcomm
  have hEBL : componentLayerOf B ≤ L :=
    (le_sup_right : componentLayerOf B ≤ generalizedFittingSubgroupOf B).trans hFLB
  have hEBnorm : IsNormalIn (componentLayerOf B) L := by
    refine ⟨hEBL, ?_⟩
    intro l hl e he
    exact (componentLayerOf_isNormalIn B).2 l (hLB hl) e he
  have hKF : ⁅K, fittingSubgroupOf B⁆ = ⊥ := by
    have hFnormB : IsNormalIn (fittingSubgroupOf B) B := fittingSubgroupOf_isNormalIn B
    have hBleN : B ≤ Subgroup.normalizer ((fittingSubgroupOf B : Subgroup G) : Set G) :=
      le_normalizer_of_isNormalIn_local hFnormB
    have hKN : K ≤ Subgroup.normalizer ((fittingSubgroupOf B : Subgroup G) : Set G) :=
      hKleB.trans hBleN
    have hFA : fittingSubgroupOf B ≤ A :=
      (le_sup_left : fittingSubgroupOf B ≤ generalizedFittingSubgroupOf B).trans hFBA
    exact component_centralizes_normalized_nilpotent hK hKN hFA
      (OddStandard.HigherRank.YamadaG23.litFit_nilpotent B)
  rcases component_le_of_normal_dichotomy hKcompL hEBL hEBnorm with hleE | hcommE
  · exact hleE
  · exfalso
    exact component_centralizes_Fstar_of_commute_E hK.2.2 hKleB hKF hcommE

/-- Under the hypotheses of Statement 1.6, both layers are trivial. -/
private theorem componentLayerOf_eq_bot_of_pair
    {G : Type u} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (A B : Subgroup G)
    (hA : IsCoatom A) (hB : IsCoatom B) (hne : A ≠ B)
    (hFAB : generalizedFittingSubgroupOf A ≤ B)
    (hFBA : generalizedFittingSubgroupOf B ≤ A) :
    componentLayerOf A = ⊥ := by
  have hEAB : componentLayerOf A ≤ componentLayerOf B := by
    rw [componentLayerOf, componentLayerOf]
    apply sSup_le
    intro K hK
    exact component_le_layer_of_fstar_contained hK hFAB hFBA
  have hEBA : componentLayerOf B ≤ componentLayerOf A := by
    rw [componentLayerOf, componentLayerOf]
    apply sSup_le
    intro K hK
    exact component_le_layer_of_fstar_contained hK hFBA hFAB
  have hEeq : componentLayerOf A = componentLayerOf B := le_antisymm hEAB hEBA
  by_contra hEne
  let N : Subgroup G := componentLayerOf A
  have hNleA : N ≤ A := componentLayerOf_le A
  have hNnormA : IsNormalIn N A := componentLayerOf_isNormalIn A
  have hNnormB : IsNormalIn N B := by
    change IsNormalIn (componentLayerOf A) B
    rw [hEeq]
    exact componentLayerOf_isNormalIn B
  have hAleN : A ≤ Subgroup.normalizer (N : Set G) :=
    le_normalizer_of_isNormalIn_local hNnormA
  have hBleN : B ≤ Subgroup.normalizer (N : Set G) :=
    le_normalizer_of_isNormalIn_local hNnormB
  let NG : Subgroup G := Subgroup.normalizer (N : Set G)
  have hNGne_top : NG ≠ ⊤ := by
    intro htop
    have hNnormG : N.Normal := by
      rw [Subgroup.normalizer_eq_top_iff] at htop
      exact htop
    rcases (haveI := hNnormG; hsimple.eq_bot_or_eq_top_of_normal N) with hbot | htopN
    · exact hEne hbot
    · have hAtop : A = ⊤ := by
        have hTopLeA : (⊤ : Subgroup G) ≤ A := by
          intro x hx
          exact hNleA (htopN ▸ hx)
        exact le_antisymm le_top hTopLeA
      exact hA.1 hAtop
  have hNGA : NG ≤ A := by
    by_cases hEq : A = NG
    · rw [hEq]
    · have hneNG : A ≠ NG := fun h => hEq h
      have hlt : A < NG := lt_of_le_of_ne hAleN hneNG
      have htop := hA.2 NG hlt
      exact False.elim (hNGne_top htop)
  have hNGB : NG ≤ B := by
    by_cases hEq : B = NG
    · rw [hEq]
    · have hneNG : B ≠ NG := fun h => hEq h
      have hlt : B < NG := lt_of_le_of_ne hBleN hneNG
      have htop := hB.2 NG hlt
      exact False.elim (hNGne_top htop)
  have hAeqNG : A = NG := le_antisymm hAleN hNGA
  have hBeqNG : B = NG := le_antisymm hBleN hNGB
  exact hne (hAeqNG.trans hBeqNG.symm)

/-! ## `O^p(F*(A))` centralizes `O_p(A)` (mirrored from the 1.8 module) -/

private theorem fittingSubgroupOf_eq_iSup_qCoreOf_local {G : Type u} [Group G] [Finite G]
    (A : Subgroup G) :
    fittingSubgroupOf A =
      ⨆ q : (Nat.card (↥A)).primeFactors.attach, qCoreOf A q.1.1 := by
  unfold fittingSubgroupOf qCoreOf
  rw [fitting_eq_sup_pCore, Subgroup.map_iSup]

/-- `F(A) ≤ F(L)` when `F*(A) ≤ L ≤ A`. -/
private theorem fittingSubgroupOf_le_of_le
    {G : Type u} [Group G] [Finite G]
    {L A : Subgroup G} (hFL : generalizedFittingSubgroupOf A ≤ L) (hLA : L ≤ A) :
    fittingSubgroupOf A ≤ fittingSubgroupOf L := by
  have hFleL : fittingSubgroupOf A ≤ L :=
    (le_sup_left : fittingSubgroupOf A ≤ generalizedFittingSubgroupOf A).trans hFL
  have hFnormL : IsNormalIn (fittingSubgroupOf A) L := by
    refine ⟨hFleL, ?_⟩
    intro l hl f hf
    exact (fittingSubgroupOf_isNormalIn A).2 l (hLA hl) f hf
  exact le_fittingSubgroupOf_of_isNormalIn_nilpotent hFleL hFnormL
    (OddStandard.HigherRank.YamadaG23.litFit_nilpotent A)

/-- `E(A) ≤ E(L)` when `F*(A) ≤ L ≤ A`. -/
private theorem componentLayerOf_le_of_le
    {G : Type u} [Group G] [Finite G]
    {L A : Subgroup G} (hFL : generalizedFittingSubgroupOf A ≤ L) (hLA : L ≤ A) :
    componentLayerOf A ≤ componentLayerOf L := by
  have hEA_le_L : componentLayerOf A ≤ L :=
    (le_sup_right : componentLayerOf A ≤ generalizedFittingSubgroupOf A).trans hFL
  have hEA_normL : IsNormalIn (componentLayerOf A) L := by
    refine ⟨hEA_le_L, ?_⟩
    intro l hl e he
    exact (componentLayerOf_isNormalIn A).2 l (hLA hl) e he
  rw [componentLayerOf, componentLayerOf]
  apply sSup_le
  intro E hE
  have hE_le_EA : E ≤ componentLayerOf A :=
    le_sSup (s := {E' : Subgroup G | IsComponentOf E' A}) (a := E) hE
  refine le_sSup (s := {E' : Subgroup G | IsComponentOf E' L}) ?_
  exact ⟨hE_le_EA.trans hEA_le_L,
    isSubnormal_of_isNormalIn_subgroup hEA_le_L hEA_normL
      (le_sSup (s := {E' : Subgroup G | IsComponentOf E' A}) (a := E) hE)
      (component_subnormal_in_layer hE),
    hE.2.2⟩

/-- `F*(A) ≤ F*(L)` when `F*(A) ≤ L ≤ A`. -/
private theorem generalizedFittingSubgroupOf_le_of_le
    {G : Type u} [Group G] [Finite G]
    {L A : Subgroup G} (hFL : generalizedFittingSubgroupOf A ≤ L) (hLA : L ≤ A) :
    generalizedFittingSubgroupOf A ≤ generalizedFittingSubgroupOf L := by
  rw [generalizedFittingSubgroupOf, generalizedFittingSubgroupOf]
  exact sup_le
    ((fittingSubgroupOf_le_of_le hFL hLA).trans le_sup_left)
    ((componentLayerOf_le_of_le hFL hLA).trans le_sup_right)

/-- A subnormal subgroup which is contained in a normal subgroup is
subnormal in that normal subgroup. -/
private theorem isSubnormal_of_subnormal_le_normal
    {G : Type u} [Group G] {S X : Subgroup G}
    (hS : S.IsSubnormal) (_hSX : S ≤ X) (_hX : X.Normal) :
    (S.subgroupOf X).IsSubnormal := by
  classical
  rcases (Subgroup.IsSubnormal.isSubnormal_iff (G := G) (H := S)).1 hS with
    ⟨n, f, hmono, hnorm, hf0, hfn⟩
  let g : ℕ → Subgroup (↥X) := fun i => (f i ⊓ X).subgroupOf X
  have hg0 : g 0 = S.subgroupOf X := by
    simp [g, hf0, Subgroup.inf_subgroupOf_right]
  have hgn : g n = ⊤ := by
    simp [g, hfn]
  have hgmono : Monotone g := by
    intro i j hij
    exact Subgroup.subgroupOf_mono X (inf_le_inf (hmono hij) le_rfl)
  have hgnorm : ∀ i, ((g i).subgroupOf (g (i + 1))).Normal := by
    intro i
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer (h := hgmono (Nat.le_succ i))]
    rw [Subgroup.le_normalizer_iff]
    intro x hx y hy
    rw [Subgroup.mem_subgroupOf]
    have hxval : (x : G) ∈ f (i + 1) ⊓ X := (Subgroup.mem_subgroupOf).mp hx
    have hyval : (y : G) ∈ f i ⊓ X := (Subgroup.mem_subgroupOf).mp hy
    constructor
    · have hxfi : (x : G) ∈ f (i + 1) := hxval.1
      have hyfi : (y : G) ∈ f i := hyval.1
      have hyfi' : (y : G) ∈ f (i + 1) := hmono (Nat.le_succ i) hyfi
      have hz := (hnorm i).conj_mem
        (n := (⟨y, hyfi'⟩ : ↥(f (i + 1))))
        (by rw [Subgroup.mem_subgroupOf]; exact hyfi)
        (g := (⟨x, hxfi⟩ : ↥(f (i + 1))))
      rw [Subgroup.mem_subgroupOf] at hz
      exact hz
    · exact X.mul_mem (X.mul_mem hxval.2 hyval.2) (X.inv_mem hxval.2)
  refine (Subgroup.IsSubnormal.isSubnormal_iff (G := X) (H := S.subgroupOf X)).2 ?_
  exact ⟨n, g, hgmono, hgnorm, hg0, hgn⟩

/-! ## `p`-part infrastructure (normalizer of `Z(O_p(F(A)))`) -/

/-- The normalizer of `Z(O_p(F(A)))` is the maximal subgroup `A` (when
`p ∈ π(F(A))`). -/
private theorem normalizer_center_qCoreOf_fitting_eq_A
    {G : Type u} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G)
    (A : Subgroup G) (hA : IsCoatom A)
    {p : ℕ} (hp : p.Prime)
    (hpF : p ∈ primesOfOrder (fittingSubgroupOf A)) :
    Subgroup.normalizer
      ((Subgroup.center (↥(qCoreOf (fittingSubgroupOf A) p))).map
        (qCoreOf (fittingSubgroupOf A) p).subtype : Set G) = A := by
  classical
  let F : Subgroup G := fittingSubgroupOf A
  let P : Subgroup G := qCoreOf F p
  let Z : Subgroup G := (Subgroup.center (↥P)).map P.subtype
  have hFleA : F ≤ A := by
    intro x hx
    rcases (Subgroup.mem_map).1 hx with ⟨f, _hf, rfl⟩
    exact f.2
  have hPleF : P ≤ F := qCoreOf_le F p
  have hPleA : P ≤ A := hPleF.trans hFleA
  have hZleP : Z ≤ P := by
    simpa [Z] using
      (Subgroup.map_subtype_le (H := P) (Subgroup.center (↥P)))
  have hZleA : Z ≤ A := hZleP.trans hPleA
  have hPnormalA : IsNormalIn P A := by
    simpa [P, qCoreOf] using
      (characteristic_subgroupOf_map_normal_in (F := fittingSubgroupOf A)
        (K := pCore p (↥(fittingSubgroupOf A)))
        (pCore_characteristic (p := p)) (fittingSubgroupOf_isNormalIn A))
  have hZnormalA : IsNormalIn Z A := by
    simpa [Z] using
      (characteristic_subgroupOf_map_normal_in (F := P)
        (K := Subgroup.center (↥P)) (center_characteristic (H := P)) hPnormalA)
  have hAleN : A ≤ Subgroup.normalizer (Z : Set G) :=
    le_normalizer_of_isNormalIn_local hZnormalA
  have hPne : P ≠ ⊥ := by
    simpa [P, F] using
      (fstar_qCoreOf_fitting_ne_bot_of_mem_primesOfOrder A p hp hpF)
  have hPnt : Nontrivial (↥P) := (Subgroup.nontrivial_iff_ne_bot P).2 hPne
  have : Fact p.Prime := ⟨hp⟩
  have hCne : (Subgroup.center (↥P)) ≠ ⊥ := by
    intro hbot
    have hnt : Nontrivial (Subgroup.center (↥P)) :=
      IsPGroup.center_nontrivial (qCoreOf_isPGroup F p)
    exact (Subgroup.nontrivial_iff_ne_bot (Subgroup.center (↥P))).1 hnt hbot
  have hZne : Z ≠ ⊥ := by
    intro hZbot
    have hcbot :=
      (Subgroup.map_eq_bot_iff_of_injective (Subgroup.center (↥P))
        (f := P.subtype) P.subtype_injective).1 hZbot
    exact hCne hcbot
  have hNne_top : Subgroup.normalizer (Z : Set G) ≠ ⊤ := by
    intro htop
    have hZnormalG : Z.Normal := (Subgroup.normalizer_eq_top_iff).mp htop
    rcases (haveI := hZnormalG; hsimple.eq_bot_or_eq_top_of_normal Z) with hbot | htopZ
    · exact hZne hbot
    · have hAtop : A = ⊤ := by
        have htopLeA : (⊤ : Subgroup G) ≤ A := by
          intro x hx
          exact hZleA (htopZ ▸ hx)
        exact le_antisymm le_top htopLeA
      exact hA.1 hAtop
  have hNleA : Subgroup.normalizer (Z : Set G) ≤ A := by
    by_cases hEq : A = Subgroup.normalizer (Z : Set G)
    · rw [hEq]
    · have hlt : A < Subgroup.normalizer (Z : Set G) :=
        lt_of_le_of_ne hAleN (by
          intro h
          exact hEq h)
      have htop := hA.2 (Subgroup.normalizer (Z : Set G)) hlt
      exact False.elim (hNne_top htop)
  exact le_antisymm hNleA hAleN

/-- For the 1.7 hypotheses with `p ∈ π(F(A))`, the centralizer of
`O_p(S)` lies in the maximal subgroup `A`. -/
private theorem centralizer_qCoreOf_S_le_A
    {G : Type u} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G)
    (A S : Subgroup G) (hA : IsCoatom A)
    (hSF : S ≤ generalizedFittingSubgroupOf A)
    (hSsub : (S.subgroupOf (generalizedFittingSubgroupOf A)).IsSubnormal)
    (hCS : generalizedFittingSubgroupOf A ⊓ Subgroup.centralizer (S : Set G) ≤ S)
    {p : ℕ} (hp : p.Prime)
    (hpF : p ∈ primesOfOrder (fittingSubgroupOf A)) :
    Subgroup.centralizer ((qCoreOf S p : Subgroup G) : Set G) ≤ A := by
  let F : Subgroup G := fittingSubgroupOf A
  let P : Subgroup G := qCoreOf F p
  let Z : Subgroup G := (Subgroup.center (↥P)).map P.subtype
  have hZleQ : Z ≤ qCoreOf S p := by
    simpa [Z, P] using
      (fstar_center_qCoreOf_fitting_le_qCoreOf_S A S hSF hSsub hCS p hp hpF)
  have hNZ : Subgroup.normalizer (Z : Set G) = A := by
    simpa [Z, P] using
      (normalizer_center_qCoreOf_fitting_eq_A hsimple A hA hp hpF)
  calc
    Subgroup.centralizer ((qCoreOf S p : Subgroup G) : Set G)
        ≤ Subgroup.centralizer (Z : Set G) :=
      Subgroup.centralizer_le (show (Z : Set G) ⊆ (qCoreOf S p : Set G) from hZleQ)
    _ ≤ Subgroup.normalizer (Z : Set G) := Subgroup.centralizer_le_normalizer (Z : Set G)
    _ = A := hNZ

/-- `O_p(F*(A)) ≤ O_p(A)`. -/
public theorem qCoreOf_generalizedFitting_le_qCoreOf
    {G : Type u} [Group G] [Finite G]
    (A : Subgroup G) (p : ℕ) (hp : p.Prime) :
    qCoreOf (generalizedFittingSubgroupOf A) p ≤ qCoreOf A p := by
  let S : Subgroup G := generalizedFittingSubgroupOf A
  let Q : Subgroup G := qCoreOf S p
  have hQnormalA : IsNormalIn Q A := by
    simpa [Q, qCoreOf] using
      (characteristic_subgroupOf_map_normal_in (F := S)
        (K := pCore p (↥S)) (pCore_characteristic (p := p))
        (generalizedFittingSubgroupOf_isNormalIn A))
  have hQp : IsPGroup p Q := qCoreOf_isPGroup S p
  exact le_qCoreOf_of_isNormalIn_pGroup A Q p hp hQnormalA.1 hQnormalA hQp

/-- Every element of a subgroup whose prime divisors avoid `p` has order
coprime to `p`. -/
private theorem order_coprime_of_primeDivisors_avoid
    {G : Type u} [Group G] [Finite G]
    (R : Subgroup G) (p : ℕ) (hp : p.Prime)
    (havoid : ∀ q : ℕ, q ∈ (Nat.card (↥R)).primeFactors → q ≠ p)
    {x : G} (hx : x ∈ R) :
    Nat.Coprime p (orderOf x) := by
  classical
  have hord_dvd : orderOf x ∣ Nat.card (↥R) := by
    let r : ↥R := ⟨x, hx⟩
    have : Fintype (↥R) := Fintype.ofFinite _
    have hord : orderOf r = orderOf x := by
      exact (orderOf_injective R.subtype R.subtype_injective r).symm
    have hdvd : orderOf r ∣ Fintype.card (↥R) := orderOf_dvd_card (G := ↥R) (x := r)
    simpa [hord, Nat.card_eq_fintype_card] using hdvd
  exact Nat.coprime_of_dvd (fun k hk hkp hkord => by
    have hkcard : k ∣ Nat.card (↥R) := hkord.trans hord_dvd
    have hkpf : k ∈ (Nat.card (↥R)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hk, hkcard, Nat.card_pos.ne'⟩
    have hkp_eq : k = p := (Nat.prime_dvd_prime_iff_eq hk hp).mp hkp
    exact (havoid k hkpf) hkp_eq)

/-- `O_π(H) ≤ O^p(H)` whenever every prime in `π` differs from `p`. -/
private theorem piCoreOf_le_pResidualOf
    {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (π : Set ℕ) (p : ℕ) (hp : p.Prime)
    (hπ : ∀ q : ℕ, q ∈ π → q ≠ p) :
    piCoreOf H π ≤ pResidualOf H p := by
  intro x hx
  have hxH : x ∈ H := piCoreOf_le H π hx
  have havoid : ∀ q : ℕ,
      q ∈ (Nat.card (↥(piCoreOf H π))).primeFactors → q ≠ p := by
    intro q hq
    exact hπ q (piCoreOf_primeDivisors H π q hq)
  exact mem_pResidualOf_of_order_coprime H p hp hxH
    (order_coprime_of_primeDivisors_avoid (piCoreOf H π) p hp havoid hx)

/-- `O_π(H)` is normal in `H`. -/
private theorem piCoreOf_isNormalIn
    {G : Type u} [Group G] [Finite G] (H : Subgroup G) (π : Set ℕ) :
    IsNormalIn (piCoreOf H π) H := by
  refine ⟨piCoreOf_le H π, ?_⟩
  intro h hh x hx
  rcases (Subgroup.mem_map).1 hx with ⟨y, hy, rfl⟩
  have hy' : (⟨h, hh⟩ : ↥H) * y * (⟨h, hh⟩ : ↥H)⁻¹ ∈ piCore π (↥H) :=
    (piCore_normal_local (G := ↥H) π).conj_mem y hy (⟨h, hh⟩ : ↥H)
  refine Subgroup.mem_map.mpr
    ⟨(⟨h, hh⟩ : ↥H) * y * (⟨h, hh⟩ : ↥H)⁻¹, hy', ?_⟩
  rfl

/-- A component of a normal subgroup of `A` is a component of `A`. -/
private theorem componentLayerOf_eq_bot_of_normal_subgroup
    {G : Type u} [Group G] [Finite G]
    {A R : Subgroup G} (hRA : R ≤ A) (hR : IsNormalIn R A)
    (hEAbot : componentLayerOf A = ⊥) :
    componentLayerOf R = ⊥ := by
  apply le_bot_iff.mp
  rw [componentLayerOf]
  refine sSup_le ?_
  intro E hE
  have hER : E ≤ R := hE.1
  have hEA : E ≤ A := hER.trans hRA
  have hEsubA : (E.subgroupOf A).IsSubnormal :=
    isSubnormal_of_isNormalIn_subgroup hRA hR hER hE.2.1
  have hEcompA : IsComponentOf E A := ⟨hEA, hEsubA, hE.2.2⟩
  have hEleLayer : E ≤ componentLayerOf A :=
    le_sSup (s := {E' : Subgroup G | IsComponentOf E' A}) hEcompA
  have hEbot : E ≤ ⊥ := hEleLayer.trans (le_of_eq hEAbot)
  exact False.elim ((Subgroup.nontrivial_iff_ne_bot E).1 hE.2.2.1 (le_bot_iff.mp hEbot))

/-- The Fitting subgroup of a normal subgroup is normal in the supergroup. -/
private theorem fittingSubgroupOf_normal_in_of_normal
    {G : Type u} [Group G]
    {A R : Subgroup G} (hR : IsNormalIn R A) :
    IsNormalIn (fittingSubgroupOf R) A := by
  simpa [fittingSubgroupOf] using
    (characteristic_subgroupOf_map_normal_in (F := R)
      (K := fittingSubgroup (↥R)) fittingSubgroup_characteristic hR)

/-- The Fitting subgroup of a normal subgroup lies in the Fitting subgroup
of the supergroup. -/
private theorem fittingSubgroupOf_le_fittingSubgroupOf_of_normal
    {G : Type u} [Group G] [Finite G]
    {A R : Subgroup G} (hRA : R ≤ A) (hR : IsNormalIn R A) :
    fittingSubgroupOf R ≤ fittingSubgroupOf A := by
  have hFRR : fittingSubgroupOf R ≤ R := by
    intro x hx
    rcases (Subgroup.mem_map).1 hx with ⟨f, _hf, rfl⟩
    exact f.2
  exact le_fittingSubgroupOf_of_isNormalIn_nilpotent
    (hFRR.trans hRA) (fittingSubgroupOf_normal_in_of_normal hR)
    (OddStandard.HigherRank.YamadaG23.litFit_nilpotent R)

/-- A normal subgroup of order coprime to `p` lies in the ambient image of
`O_p'(H)`. -/
private theorem le_pPrimeCore_map_of_normal_of_coprime
    {G : Type u} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {H K : Subgroup G}
    (hKH : K ≤ H) (hKnorm : (K.subgroupOf H).Normal)
    (hcop : Nat.Coprime p (Nat.card K)) :
    K ≤ (pPrimeCore p (↥H)).map H.subtype := by
  have hcard : Nat.card (K.subgroupOf H) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv
  have hcop' : Nat.Coprime p (Nat.card (K.subgroupOf H)) := by
    rwa [hcard]
  have hsub : K.subgroupOf H ≤ pPrimeCore p (↥H) := le_sSup ⟨hKnorm, hcop'⟩
  have hmap := Subgroup.map_mono (f := H.subtype) hsub
  have hmapK : (K.subgroupOf H).map H.subtype = K :=
    Subgroup.map_subgroupOf_eq_of_le hKH
  simpa [hmapK] using hmap

/-- A normal `p`-subgroup and a normal subgroup of order coprime to `p`
of the same subgroup commute. -/
public theorem commutator_eq_bot_of_normal_pgroup_pPrime
    {G : Type u} [Group G] [Finite G]
    (L : Subgroup G) (p : ℕ) (hp : p.Prime)
    (P K : Subgroup G)
    (hPL : P ≤ L) (hPnorm : IsNormalIn P L) (hPp : IsPGroup p P)
    (hKL : K ≤ L) (hKnorm : IsNormalIn K L)
    (hKcop : Nat.Coprime p (Nat.card K)) :
    ⁅P, K⁆ = ⊥ := by
  let : Fact p.Prime := ⟨hp⟩
  have hPle : P ≤ qCoreOf L p :=
    le_qCoreOf_of_isNormalIn_pGroup L P p hp hPL hPnorm hPp
  have hKle : K ≤ (pPrimeCore p (↥L)).map L.subtype :=
    le_pPrimeCore_map_of_normal_of_coprime (H := L) (K := K) hKL
      (Subgroup.normal_subgroupOf_of_le_normalizer (H := L) (N := K)
        (le_normalizer_of_isNormalIn_local hKnorm)) hKcop
  have hcentK : K ≤ Subgroup.centralizer ((qCoreOf L p : Subgroup G) : Set G) :=
    hKle.trans (pPrimeCore_map_le_centralizer_pCore_map (p := p) L)
  have hPcentK : P ≤ Subgroup.centralizer (K : Set G) := by
    intro x hx y hy
    have hcomm := (Subgroup.mem_centralizer_iff.mp (hcentK hy)) x (hPle hx)
    exact hcomm.symm
  exact (Subgroup.commutator_eq_bot_iff_le_centralizer (H₁ := P) (H₂ := K)).mpr hPcentK

/-- If the prime divisors of `|R|` avoid `p`, then the order of every
subgroup of `R` is coprime to `p`. -/
private theorem coprime_card_of_subset_primeDivisors
    {G : Type u} [Group G] [Finite G]
    {K R : Subgroup G} (hKR : K ≤ R) (p : ℕ) (hp : p.Prime)
    (havoid : ∀ q : ℕ, q ∈ (Nat.card (↥R)).primeFactors → q ≠ p) :
    Nat.Coprime p (Nat.card (↥K)) := by
  exact Nat.coprime_of_dvd (fun k hk hkp hkd => by
    have hkR : k ∣ Nat.card (↥R) := hkd.trans (Subgroup.card_dvd_of_le hKR)
    have hkpf : k ∈ (Nat.card (↥R)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hk, hkR, Nat.card_pos.ne'⟩
    exact (havoid k hkpf) ((Nat.prime_dvd_prime_iff_eq hk hp).mp hkp))

/-- `O_p(B)` centralizes `F(O_π(A))` whenever the primes of `π` avoid
`p`. -/
private theorem qCoreOf_B_p_commute_fitting_piCore
    {G : Type u} [Group G] [Finite G]
    (A B : Subgroup G) (p : ℕ) (hp : p.Prime) (π : Set ℕ)
    (hπ : ∀ q : ℕ, q ∈ π → q ≠ p)
    (hFAB : generalizedFittingSubgroupOf A ≤ B)
    (hFBA : generalizedFittingSubgroupOf B ≤ A) :
    ⁅qCoreOf B p, fittingSubgroupOf (piCoreOf A π)⁆ = ⊥ := by
  let L : Subgroup G := A ⊓ B
  let R : Subgroup G := piCoreOf A π
  let K : Subgroup G := fittingSubgroupOf R
  let Q : Subgroup G := qCoreOf B p
  have hLA : L ≤ A := inf_le_left
  have hLB : L ≤ B := inf_le_right
  have hRA : R ≤ A := piCoreOf_le A π
  have hRnormA : IsNormalIn R A := piCoreOf_isNormalIn A π
  have hQleFB : Q ≤ fittingSubgroupOf B := qCoreOf_le_fittingSubgroupOf B p hp
  have hFBleA : fittingSubgroupOf B ≤ A :=
    (le_sup_left : fittingSubgroupOf B ≤ generalizedFittingSubgroupOf B).trans hFBA
  have hFBleB : fittingSubgroupOf B ≤ B :=
    (le_sup_left : fittingSubgroupOf B ≤ generalizedFittingSubgroupOf B).trans
      (generalizedFittingSubgroupOf_le B)
  have hQleL : Q ≤ L := le_inf (hQleFB.trans hFBleA) (hQleFB.trans hFBleB)
  have hQnormL : IsNormalIn Q L := by
    refine ⟨hQleL, ?_⟩
    intro l hl q hq
    exact (qCoreOf_normal_in B p).2 l (hLB hl) q hq
  have hKleFA : K ≤ fittingSubgroupOf A :=
    fittingSubgroupOf_le_fittingSubgroupOf_of_normal hRA hRnormA
  have hFAleA : fittingSubgroupOf A ≤ A := by
    intro x hx
    rcases (Subgroup.mem_map).1 hx with ⟨f, _hf, rfl⟩
    exact f.2
  have hFAleB : fittingSubgroupOf A ≤ B :=
    (le_sup_left : fittingSubgroupOf A ≤ generalizedFittingSubgroupOf A).trans hFAB
  have hKleL : K ≤ L := le_inf (hKleFA.trans hFAleA) (hKleFA.trans hFAleB)
  have hKnormA : IsNormalIn K A := fittingSubgroupOf_normal_in_of_normal hRnormA
  have hKnormL : IsNormalIn K L := by
    refine ⟨hKleL, ?_⟩
    intro l hl k hk
    exact hKnormA.2 l (hLA hl) k hk
  have havoid : ∀ q : ℕ,
      q ∈ (Nat.card (↥R)).primeFactors → q ≠ p := by
    intro q hq
    exact hπ q (piCoreOf_primeDivisors A π q hq)
  have hKR : K ≤ R := by
    intro x hx
    rcases (Subgroup.mem_map).1 hx with ⟨f, _hf, rfl⟩
    exact f.2
  have hKcop : Nat.Coprime p (Nat.card (↥K)) :=
    coprime_card_of_subset_primeDivisors hKR p hp havoid
  exact commutator_eq_bot_of_normal_pgroup_pPrime L p hp Q K
    hQleL hQnormL (qCoreOf_isPGroup B p) hKleL hKnormL hKcop

/-! ## Final p-part infrastructure (Thompson/normalizer chain) -/

/-- The centralizer in `B` of a subgroup normal in `B` is normal in `B`. -/
private theorem isNormalIn_centralizer_of_isNormalIn
    {G : Type u} [Group G]
    {B N : Subgroup G} (hN : IsNormalIn N B) :
    IsNormalIn (Subgroup.centralizer (N : Set G) ⊓ B) B := by
  refine ⟨inf_le_right, ?_⟩
  intro b hb c hc
  have hcC : c ∈ Subgroup.centralizer (N : Set G) := hc.1
  have hcB : c ∈ B := hc.2
  have hbC : b * c * b⁻¹ ∈ B := B.mul_mem (B.mul_mem hb hcB) (B.inv_mem hb)
  have hbC' : b * c * b⁻¹ ∈ Subgroup.centralizer (N : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro n hn
    have hbn : b⁻¹ * n * b ∈ N := by
      simpa using hN.2 b⁻¹ (B.inv_mem hb) n hn
    have hcomm : c * (b⁻¹ * n * b) = (b⁻¹ * n * b) * c :=
      ((Subgroup.mem_centralizer_iff.mp hcC) (b⁻¹ * n * b) hbn).symm
    calc
      n * (b * c * b⁻¹) = b * ((b⁻¹ * n * b) * c) * b⁻¹ := by group
      _ = b * (c * (b⁻¹ * n * b)) * b⁻¹ := by rw [hcomm]
      _ = (b * c * b⁻¹) * n := by group
  exact ⟨hbC', hbC⟩

/-- A commutator of an element centralizing `N` with an element of `B`
centralizes `N`, when `N` is normal in `B`. -/
private theorem commutatorElement_mem_centralizer_of_mem_centralizer_normal
    {G : Type u} [Group G]
    {B N : Subgroup G} (hN : IsNormalIn N B)
    {x h : G} (_hxB : x ∈ B) (hhB : h ∈ B)
    (hxN : x ∈ Subgroup.centralizer (N : Set G)) :
    ⁅x, h⁆ ∈ Subgroup.centralizer (N : Set G) := by
  let X : Subgroup G := Subgroup.zpowers x
  let H : Subgroup G := Subgroup.zpowers h
  have hXleC : X ≤ Subgroup.centralizer (N : Set G) :=
    Subgroup.zpowers_le.mpr hxN
  have hXc : ⁅N, X⁆ = ⊥ := by
    rw [Subgroup.commutator_comm]
    exact (Subgroup.commutator_eq_bot_iff_le_centralizer
      (H₁ := X) (H₂ := N)).2 hXleC
  have hHleN : H ≤ Subgroup.normalizer (N : Set G) :=
    Subgroup.zpowers_le.mpr (le_normalizer_of_isNormalIn_local hN hhB)
  have hHn : ⁅H, N⁆ ≤ N := by
    have hNn : ⁅N, H⁆ ≤ N :=
      (Subgroup.le_normalizer_iff_commutator_le_left (H := H) (K := N)).1 hHleN
    rwa [Subgroup.commutator_comm] at hNn
  have h1 : ⁅⁅H, N⁆, X⁆ = ⊥ := by
    apply le_antisymm
    · calc
        ⁅⁅H, N⁆, X⁆ ≤ ⁅N, X⁆ := Subgroup.commutator_mono hHn le_rfl
        _ = ⊥ := hXc
    · exact bot_le
  have h2 : ⁅⁅N, X⁆, H⁆ = ⊥ := by
    rw [hXc]
    simp
  have hRot : ⁅⁅X, H⁆, N⁆ = ⊥ :=
    Subgroup.commutator_commutator_eq_bot_of_rotate
      (H₁ := X) (H₂ := H) (H₃ := N)
      (by simpa [Subgroup.commutator_comm] using h1)
      (by simpa [Subgroup.commutator_comm] using h2)
  have hmem : ⁅x, h⁆ ∈ ⁅X, H⁆ :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_zpowers x) (Subgroup.mem_zpowers h)
  exact (Subgroup.commutator_eq_bot_iff_le_centralizer
    (H₁ := ⁅X, H⁆) (H₂ := N)).1 hRot hmem

/-- If one side of a commutator centralizes a subgroup whose centralizer is
normal in the containing group, the whole commutator centralizes it. -/
private theorem commutator_le_centralizer_of_le_centralizer_normal
    {G : Type u} [Group G]
    {B N X H : Subgroup G}
    (hXB : X ≤ B) (hHB : H ≤ B)
    (hNnorm : IsNormalIn N B)
    (hXc : X ≤ Subgroup.centralizer (N : Set G)) :
    ⁅X, H⁆ ≤ Subgroup.centralizer (N : Set G) ⊓ B := by
  have hC : ⁅X, H⁆ ≤ Subgroup.centralizer (N : Set G) := by
    rw [Subgroup.commutator_le]
    intro x hx h hh
    exact commutatorElement_mem_centralizer_of_mem_centralizer_normal
      hNnorm (hXB hx) (hHB hh) (hXc hx)
  intro x hx
  exact ⟨hC hx, (Subgroup.commutator_le_sup X H).trans (sup_le hXB hHB) hx⟩

/-- The image of a Sylow subgroup of a normal nilpotent subgroup lies in the
corresponding `p`-core. -/
private theorem map_sylow_normal_nilpotent_le_pCore
    {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    (hnil : Group.IsNilpotent N) (p : ℕ) [Fact p.Prime]
    (S : Sylow p N) :
    S.map N.subtype ≤ pCore p G := by
  have hSchar : (S : Subgroup N).Characteristic :=
    Sylow.characteristic_of_normal S (Group.IsNilpotent.sylow_normal hnil p S)
  have hNtop : IsNormalIn N (⊤ : Subgroup G) := by
    refine ⟨fun x hx => trivial, ?_⟩
    intro g _hg x hx
    exact (inferInstance : N.Normal).conj_mem x hx g
  have hSmapN : IsNormalIn (S.map N.subtype) (⊤ : Subgroup G) :=
    characteristic_subgroupOf_map_normal_in (F := N) (K := S) hSchar hNtop
  have hSmapP : IsPGroup p (S.map N.subtype) :=
    S.isPGroup.map N.subtype
  have hmem : S.map N.subtype ∈
      {K : Subgroup G | K.Normal ∧ IsPGroup p K} :=
    ⟨(Subgroup.normalizer_eq_top_iff).mp (by
      have hle : (⊤ : Subgroup G) ≤ Subgroup.normalizer (S.map N.subtype : Set G) :=
        le_normalizer_of_isNormalIn_local hSmapN
      simpa using hle), hSmapP⟩
  exact le_sSup hmem

/-- A `p`-subgroup of the Fitting subgroup of `B` lies in `O_p(B)`. -/
private theorem le_qCoreOf_of_isPGroup_of_le_fitting
    {G : Type u} [Group G] [Finite G]
    (B P : Subgroup G) (p : ℕ) (hp : p.Prime)
    (hPB : P ≤ B) (hPF : P ≤ fittingSubgroupOf B)
    (hPp : IsPGroup p P) :
    P ≤ qCoreOf B p := by
  let : Fact p.Prime := ⟨hp⟩
  let F : Subgroup (↥B) := (fittingSubgroupOf B).subgroupOf B
  have hFleB : fittingSubgroupOf B ≤ B := by
    intro x hx
    rcases (Subgroup.mem_map).1 hx with ⟨f, _hf, rfl⟩
    exact f.2
  have hFnormB : IsNormalIn (fittingSubgroupOf B) B := fittingSubgroupOf_isNormalIn B
  have : F.Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hFleB]
    exact le_normalizer_of_isNormalIn_local hFnormB
  have hFnil : Group.IsNilpotent F := by
    have hFnil' : Group.IsNilpotent (↥(fittingSubgroupOf B)) :=
      OddStandard.HigherRank.YamadaG23.litFit_nilpotent B
    have : Group.IsNilpotent (↥(fittingSubgroupOf B)) := hFnil'
    exact Group.nilpotent_of_mulEquiv
      (Subgroup.subgroupOfEquivOfLe hFleB).symm
  let P' : Subgroup (↥B) := P.subgroupOf B
  have hP'F : P' ≤ F := Subgroup.subgroupOf_mono B hPF
  have hP'p : IsPGroup p (↥P') :=
    hPp.of_equiv (Subgroup.subgroupOfEquivOfLe hPB).symm
  let P'' : Subgroup (↥F) := P'.subgroupOf F
  have hP''p : IsPGroup p (↥P'') :=
    hP'p.of_equiv (Subgroup.subgroupOfEquivOfLe hP'F).symm
  rcases IsPGroup.exists_le_sylow hP''p with ⟨S, hP''S⟩
  have hSp : S.map F.subtype ≤ pCore p (↥B) :=
    map_sylow_normal_nilpotent_le_pCore (G := ↥B) F hFnil p S
  have hPleSp : P' ≤ S.map F.subtype := by
    intro x hx
    have hxF : x ∈ F := by
      exact Subgroup.subgroupOf_mono B hPF (Subgroup.mem_subgroupOf.mp hx)
    let y : ↥F := ⟨x, hxF⟩
    have hxP'' : y ∈ P'' := by
      rw [Subgroup.mem_subgroupOf]
      exact hx
    have hxS : y ∈ (S : Subgroup (↥F)) := hP''S hxP''
    exact Subgroup.mem_map.mpr ⟨y, hxS, rfl⟩
  have hPmap : (S.map F.subtype).map B.subtype ≤ qCoreOf B p := by
    exact Subgroup.map_mono (f := B.subtype) hSp
  have hPle : P ≤ (S.map F.subtype).map B.subtype := by
    intro x hx
    have hxP' : (⟨x, hPB hx⟩ : ↥B) ∈ P' := by
      rw [Subgroup.mem_subgroupOf]
      exact hx
    have hxS : (⟨x, hPB hx⟩ : ↥B) ∈ S.map F.subtype := hPleSp hxP'
    exact Subgroup.mem_map.mpr ⟨⟨x, hPB hx⟩, hxS, rfl⟩
  exact hPle.trans hPmap

/-! ## Final assembly: the two-prime contradiction (KS 10.1.4) -/

/-- The Fitting subgroup of an `r`-group is the whole group. -/
private lemma fittingSubgroupOf_qCoreOf_eq_self
    {G : Type u} [Group G] [Finite G]
    (B : Subgroup G) {r : ℕ} (hr : r.Prime) :
    fittingSubgroupOf (qCoreOf B r) = qCoreOf B r := by
  let : Fact r.Prime := ⟨hr⟩
  have hnil : Group.IsNilpotent (↥(qCoreOf B r)) :=
    IsPGroup.isNilpotent (p := r) (qCoreOf_isPGroup B r)
  have htop : fittingSubgroup (↥(qCoreOf B r)) = ⊤ :=
    fitting_eq_top_of_nilpotent (↥(qCoreOf B r))
  unfold fittingSubgroupOf
  rw [htop]
  ext x
  simp

/-- The Fitting subgroup of the Fitting subgroup is itself. -/
private lemma fittingSubgroupOf_fittingSubgroupOf_eq_self
    {G : Type u} [Group G] [Finite G] (B : Subgroup G) :
    fittingSubgroupOf (fittingSubgroupOf B) = fittingSubgroupOf B := by
  have hnil : Group.IsNilpotent (↥(fittingSubgroupOf B)) :=
    OddStandard.HigherRank.YamadaG23.litFit_nilpotent B
  have htop : fittingSubgroup (↥(fittingSubgroupOf B)) = ⊤ :=
    fitting_eq_top_of_nilpotent (↥(fittingSubgroupOf B))
  change (fittingSubgroup (↥(fittingSubgroupOf B))).map
      (fittingSubgroupOf B).subtype = fittingSubgroupOf B
  rw [htop]
  ext x
  simp

/-- Under the 1.6 containments, `O_p(A)` centralizes `O_q(B)` for distinct
primes `p ≠ q` (KS 10.1.4: "subgroups of coprime order of `F(A)` and
`F(B)` centralize each other"). -/
private lemma qCoreOf_commute_cross
    {G : Type u} [Group G] [Finite G]
    (A B : Subgroup G) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hFAB : generalizedFittingSubgroupOf A ≤ B)
    (hFBA : generalizedFittingSubgroupOf B ≤ A) :
    ⁅qCoreOf A p, qCoreOf B q⁆ = ⊥ := by
  have h1 : ⁅qCoreOf B q, fittingSubgroupOf (piCoreOf A {p})⁆ = ⊥ :=
    qCoreOf_B_p_commute_fitting_piCore A B q hq {p}
      (by intro r hr; rw [Set.mem_singleton_iff] at hr; rw [hr]; exact hne)
      hFAB hFBA
  have h2 : ⁅qCoreOf B q, qCoreOf A p⁆ = ⊥ := by
    rw [← qCoreOf_eq_piCoreOf_singleton A p hp] at h1
    rw [fittingSubgroupOf_qCoreOf_eq_self A hp] at h1
    exact h1
  exact (Subgroup.commutator_comm (H₁ := qCoreOf B q) (H₂ := qCoreOf A p)).symm.trans h2

/-- A subgroup centralizing every member of a family centralizes the
join. -/
private lemma le_centralizer_of_centralizes_iSup
    {G : Type u} [Group G] {ι : Type*} (C : Subgroup G) (X : ι → Subgroup G)
    (h : ∀ i : ι, C ≤ Subgroup.centralizer ((X i : Subgroup G) : Set G)) :
    C ≤ Subgroup.centralizer ((⨆ i : ι, X i : Subgroup G) : Set G) := by
  intro c hc
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  rw [Subgroup.iSup_eq_closure] at hx
  refine Subgroup.closure_induction'' ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases (Set.mem_iUnion).1 hy with ⟨i, hyi⟩
    exact (Subgroup.mem_centralizer_iff.mp (h i hc)) y hyi
  · intro y hy
    rcases (Set.mem_iUnion).1 hy with ⟨i, hyi⟩
    exact (Subgroup.mem_centralizer_iff.mp (h i hc)) y⁻¹ ((X i).inv_mem hyi)
  · simp
  · intro y z _ _ hyP hzP
    calc
      (y * z) * c = y * (z * c) := by group
      _ = y * (c * z) := by rw [hzP]
      _ = (y * c) * z := by group
      _ = (c * y) * z := by rw [hyP]
      _ = c * (y * z) := by group

/-- If `A` and `B` both normalize `D` and both commute with `C` modulo
`D`, then the join of `A` and `B` commutes with `C` modulo `D`. -/
private lemma commutator_sup_le_of_commutator_le_and_normalize
    {G : Type u} [Group G]
    (A B C D : Subgroup G)
    (hAC : ⁅A, C⁆ ≤ D) (hBC : ⁅B, C⁆ ≤ D)
    (hAD : A ≤ Subgroup.normalizer (D : Set G))
    (hBD : B ≤ Subgroup.normalizer (D : Set G)) :
    ⁅A ⊔ B, C⁆ ≤ D := by
  rw [Subgroup.commutator_le]
  intro x hx c hc
  rw [Subgroup.sup_eq_closure] at hx
  have hsupN : A ⊔ B ≤ Subgroup.normalizer (D : Set G) := sup_le hAD hBD
  refine Subgroup.closure_induction (k := ((A : Set G) ∪ (B : Set G)))
    (p := fun y _hy => ⁅y, c⁆ ∈ D) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with hyA | hyB
    · exact hAC (Subgroup.commutator_mem_commutator hyA hc)
    · exact hBC (Subgroup.commutator_mem_commutator hyB hc)
  · simp
  · intro y z _hy _hz hyP hzP
    have hyN : y ∈ Subgroup.normalizer (D : Set G) := hsupN (by
      simpa [Subgroup.sup_eq_closure] using _hy)
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact D.mul_mem (((Subgroup.mem_normalizer_iff.mp hyN) ⁅z, c⁆).1 hzP) hyP
  · intro y _hy hyP
    have hyN : y ∈ Subgroup.normalizer (D : Set G) := hsupN (by
      simpa [Subgroup.sup_eq_closure] using _hy)
    have hyNinv : y⁻¹ ∈ Subgroup.normalizer (D : Set G) :=
      (Subgroup.normalizer (D : Set G)).inv_mem hyN
    have hcyD : ⁅c, y⁆ ∈ D := by
      simpa [commutatorElement_inv] using D.inv_mem hyP
    rw [commutatorElement_inv_left]
    simpa using ((Subgroup.mem_normalizer_iff.mp hyNinv) ⁅c, y⁆).1 hcyD

/-- The commutator of two `subgroupOf`-restricted subgroups is the
restriction of the commutator. -/
private lemma commutator_subgroupOf_eq
    {G : Type u} [Group G] (B X Q : Subgroup G)
    (hXB : X ≤ B) (hQB : Q ≤ B) :
    ⁅X.subgroupOf B, Q.subgroupOf B⁆ = (⁅X, Q⁆).subgroupOf B := by
  ext x
  constructor
  · intro hx
    rw [Subgroup.mem_subgroupOf]
    have hmap : (⁅X.subgroupOf B, Q.subgroupOf B⁆).map B.subtype = ⁅X, Q⁆ :=
      commutator_subgroupOf_map_eq B Q X hQB hXB
    have hxmap : (x : G) ∈ (⁅X.subgroupOf B, Q.subgroupOf B⁆).map B.subtype :=
      Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
    exact hmap ▸ hxmap
  · intro hx
    rw [Subgroup.mem_subgroupOf] at hx
    have hxmap : (x : G) ∈ (⁅X.subgroupOf B, Q.subgroupOf B⁆).map B.subtype := by
      rw [commutator_subgroupOf_map_eq B Q X hQB hXB]
      exact hx
    rcases Subgroup.mem_map.mp hxmap with ⟨y, hy, hyx⟩
    have hyx' : y = x := by
      apply Subtype.ext
      exact hyx
    simpa [hyx'] using hy

/-- Three-Subgroups Lemma with containment: if `[X, Q, P]` lies in the
normal subgroup `O` of `B` and `[P, Q] = 1`, then `[X, P, Q]` lies in
`O` (all subgroups inside `B`). -/
private lemma commutator_three_subgroups_le
    {G : Type u} [Group G] [Finite G]
    (B O X P Q : Subgroup G)
    (hOB : IsNormalIn O B) (hXB : X ≤ B) (hPB : P ≤ B) (hQB : Q ≤ B)
    (h1 : ⁅⁅X, Q⁆, P⁆ ≤ O) (hPQ : ⁅P, Q⁆ = ⊥) :
    ⁅⁅X, P⁆, Q⁆ ≤ O := by
  let H : Type u := ↥B
  let O' : Subgroup H := O.subgroupOf B
  have hO'norm : O'.Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hOB.1]
    exact le_normalizer_of_isNormalIn_local hOB
  let : O'.Normal := hO'norm
  let π : H →* H ⧸ O' := QuotientGroup.mk' O'
  let X' : Subgroup (H ⧸ O') := (X.subgroupOf B).map π
  let P' : Subgroup (H ⧸ O') := (P.subgroupOf B).map π
  let Q' : Subgroup (H ⧸ O') := (Q.subgroupOf B).map π
  have hXQ_leB : ⁅X, Q⁆ ≤ B := (Subgroup.commutator_le_sup X Q).trans (sup_le hXB hQB)
  have hXQP_leB : ⁅⁅X, Q⁆, P⁆ ≤ B :=
    (Subgroup.commutator_le_sup ⁅X, Q⁆ P).trans (sup_le hXQ_leB hPB)
  have hXP_leB : ⁅X, P⁆ ≤ B := (Subgroup.commutator_le_sup X P).trans (sup_le hXB hPB)
  have hXQP_leB' : ⁅⁅X, P⁆, Q⁆ ≤ B :=
    (Subgroup.commutator_le_sup ⁅X, P⁆ Q).trans (sup_le hXP_leB hQB)
  have hsub1 : (⁅⁅X, Q⁆, P⁆).subgroupOf B =
      ⁅⁅X.subgroupOf B, Q.subgroupOf B⁆, P.subgroupOf B⁆ := by
    rw [← commutator_subgroupOf_eq B ⁅X, Q⁆ P hXQ_leB hPB]
    rw [← commutator_subgroupOf_eq B X Q hXB hQB]
  have htrans1 : ((⁅⁅X, Q⁆, P⁆).subgroupOf B).map π = ⁅⁅X', Q'⁆, P'⁆ := by
    rw [hsub1]
    simp [X', P', Q', Subgroup.map_commutator]
  have hOmap : O'.map π = ⊥ := by
    apply (Subgroup.map_eq_bot_iff (f := π) (H := O')).2
    intro x hx
    exact (QuotientGroup.ker_mk' O').symm ▸ hx
  have hmapbot1 : ((⁅⁅X, Q⁆, P⁆).subgroupOf B).map π = ⊥ := by
    have hleO' : (⁅⁅X, Q⁆, P⁆).subgroupOf B ≤ O' := Subgroup.subgroupOf_mono B h1
    exact le_antisymm
      ((Subgroup.map_mono (f := π) hleO').trans (le_of_eq hOmap)) bot_le
  have h1' : ⁅⁅X', Q'⁆, P'⁆ = ⊥ := by
    simpa [htrans1] using hmapbot1
  have hPQs : ⁅⁅P, Q⁆, X⁆ = ⊥ := by
    simp [hPQ]
  have hsub2 : (⁅⁅P, Q⁆, X⁆).subgroupOf B =
      ⁅⁅P.subgroupOf B, Q.subgroupOf B⁆, X.subgroupOf B⁆ := by
    rw [← commutator_subgroupOf_eq B ⁅P, Q⁆ X
      ((Subgroup.commutator_le_sup P Q).trans (sup_le hPB hQB)) hXB]
    rw [← commutator_subgroupOf_eq B P Q hPB hQB]
  have htrans2 : ((⁅⁅P, Q⁆, X⁆).subgroupOf B).map π = ⁅⁅P', Q'⁆, X'⁆ := by
    rw [hsub2]
    simp [X', P', Q', Subgroup.map_commutator]
  have h2' : ⁅⁅P', Q'⁆, X'⁆ = ⊥ := by
    simpa [hPQs] using htrans2.symm
  have hrot2 : ⁅⁅Q', X'⁆, P'⁆ = ⊥ := by
    rw [Subgroup.commutator_comm (H₁ := Q') (H₂ := X')]
    exact h1'
  have h3' : ⁅⁅X', P'⁆, Q'⁆ = ⊥ :=
    Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := X') (H₂ := P') (H₃ := Q')
      h2' hrot2
  have hsub3 : (⁅⁅X, P⁆, Q⁆).subgroupOf B =
      ⁅⁅X.subgroupOf B, P.subgroupOf B⁆, Q.subgroupOf B⁆ := by
    rw [← commutator_subgroupOf_eq B ⁅X, P⁆ Q hXP_leB hQB]
    rw [← commutator_subgroupOf_eq B X P hXB hPB]
  have htrans3 : ((⁅⁅X, P⁆, Q⁆).subgroupOf B).map π = ⁅⁅X', P'⁆, Q'⁆ := by
    rw [hsub3]
    simp [X', P', Q', Subgroup.map_commutator]
  have hmapbot3 : ((⁅⁅X, P⁆, Q⁆).subgroupOf B).map π = ⊥ := by
    simpa [htrans3] using h3'
  have hleO'3 : (⁅⁅X, P⁆, Q⁆).subgroupOf B ≤ O' := by
    have hker : π.ker = O' := QuotientGroup.ker_mk' O'
    simpa [hker] using (Subgroup.map_eq_bot_iff (f := π)
      (H := (⁅⁅X, P⁆, Q⁆).subgroupOf B)).1 (by simpa [hker] using hmapbot3)
  intro x hx
  have hxB' : x ∈ B := hXQP_leB' hx
  have hxsub : (⟨x, hxB'⟩ : ↥B) ∈ (⁅⁅X, P⁆, Q⁆).subgroupOf B := by
    rw [Subgroup.mem_subgroupOf]
    exact hx
  have hxO' : (⟨x, hxB'⟩ : ↥B) ∈ O' := hleO'3 hxsub
  exact (Subgroup.mem_subgroupOf).1 hxO'

/-- A normal `p`-subgroup of a subgroup which is normal in `B` lies in
`O_p(B)`. -/
private lemma le_qCoreOf_of_isNormalIn_chain
    {G : Type u} [Group G] [Finite G]
    (M B : Subgroup G) (p : ℕ) (_hp : p.Prime)
    {N : Subgroup G} (hNM : IsNormalIn N M) (hMB : IsNormalIn M B) (hNp : IsPGroup p N) :
    N ≤ qCoreOf B p := by
  have h1 : N ≤ qCoreOf M p := le_qCoreOf_of_normal_isPGroup M N p hNM.1 (by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hNM.1]
    exact le_normalizer_of_isNormalIn_local hNM) hNp
  have h2 : qCoreOf M p ≤ qCoreOf B p := by
    have hOMB : IsNormalIn (qCoreOf M p) B := by
      have h := map_characteristic_isNormalIn_of_isNormalIn (H := M) (N := B)
        (pCore p (↥M)) (pCore_characteristic (p := p)) hMB
      simpa [qCoreOf] using h
    exact le_qCoreOf_of_normal_isPGroup B (qCoreOf M p) p hOMB.1 (by
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer hOMB.1]
      exact le_normalizer_of_isNormalIn_local hOMB) (qCoreOf_isPGroup M p)
  exact h1.trans h2

/-- For distinct primes, a `q`-group has order coprime to `p`. -/
private lemma coprime_card_of_isPGroup_ne
    {G : Type u} [Group G] [Finite G] (P : Subgroup G) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hP : IsPGroup q P) :
    Nat.Coprime p (Nat.card (↥P)) := by
  let : Fact q.Prime := ⟨hq⟩
  rcases IsPGroup.iff_card.mp hP with ⟨n, hn⟩
  rw [hn]
  simpa using ((Nat.coprime_primes hp hq).2 hne).pow 1 n

/-- If `q ∈ π(F(A))`, then `O_q(A) ≠ 1`. -/
private lemma qCoreOf_ne_bot_of_mem_primesOfOrder
    {G : Type u} [Group G] [Finite G]
    (A : Subgroup G) {q : ℕ} (hq : q.Prime) (hqA : q ∈ primesOfOrder (fittingSubgroupOf A)) :
    qCoreOf A q ≠ ⊥ := by
  have hQFA : qCoreOf (fittingSubgroupOf A) q ≠ ⊥ :=
    fstar_qCoreOf_fitting_ne_bot_of_mem_primesOfOrder A q hq hqA
  have hle : qCoreOf (fittingSubgroupOf A) q ≤ qCoreOf A q :=
    qCoreOf_fitting_le_qCoreOf A q hq
  intro hbot
  exact hQFA (le_bot_iff.mp (hle.trans (le_of_eq hbot)))

/-- If `O_q(A) ≠ 1`, then `q ∈ π(F(A))`. -/
private lemma mem_primesOfOrder_of_qCoreOf_ne_bot
    {G : Type u} [Group G] [Finite G]
    (A : Subgroup G) {q : ℕ} (hq : q.Prime) (hQ : qCoreOf A q ≠ ⊥) :
    q ∈ primesOfOrder (fittingSubgroupOf A) := by
  let P : Subgroup G := qCoreOf A q
  have hPleF : P ≤ fittingSubgroupOf A := qCoreOf_le_fittingSubgroupOf A q hq
  have hPp : IsPGroup q P := qCoreOf_isPGroup A q
  let : Fact q.Prime := ⟨hq⟩
  rcases IsPGroup.iff_card.mp hPp with ⟨n, hn⟩
  have hnt : Nontrivial (↥P) := (Subgroup.nontrivial_iff_ne_bot P).2 hQ
  let : Fintype (↥P) := Fintype.ofFinite _
  have hcard_ne_one : Fintype.card (↥P) ≠ 1 :=
    ne_of_gt (Fintype.one_lt_card_iff_nontrivial.2 hnt)
  have hkpos : n ≠ 0 := by
    intro hn0
    have hcard : Fintype.card (↥P) = 1 := by
      simpa [hn0, Nat.card_eq_fintype_card] using hn
    exact hcard_ne_one hcard
  have hqdvd : q ∣ Nat.card (↥P) := by
    rw [hn]
    exact ⟨q ^ (n - 1), by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hkpos)]⟩
  have hqdvdF : q ∣ Nat.card (↥(fittingSubgroupOf A)) :=
    hqdvd.trans (Subgroup.card_dvd_of_le hPleF)
  exact Nat.mem_primeFactors.mpr ⟨hq, hqdvdF, Nat.card_pos.ne'⟩

/-- `O_q(F(B)) = O_q(B)`: the `q`-core of the Fitting subgroup is the
`q`-core. -/
private lemma qCoreOf_fittingSubgroupOf_eq_qCoreOf
    {G : Type u} [Group G] [Finite G]
    (B : Subgroup G) (q : ℕ) (hq : q.Prime) :
    qCoreOf (fittingSubgroupOf B) q = qCoreOf B q := by
  apply le_antisymm
  · exact qCoreOf_fitting_le_qCoreOf B q hq
  · have hQBF : qCoreOf B q ≤ fittingSubgroupOf B := qCoreOf_le_fittingSubgroupOf B q hq
    have hQBnF : IsNormalIn (qCoreOf B q) (fittingSubgroupOf B) := by
      refine ⟨hQBF, ?_⟩
      intro f hf x hx
      have hfB : f ∈ B := by
        rcases (Subgroup.mem_map).1 hf with ⟨g, _hg, rfl⟩
        exact g.2
      exact (qCoreOf_normal_in B q).2 f hfB x hx
    exact le_qCoreOf_of_normal_isPGroup (fittingSubgroupOf B) (qCoreOf B q) q hQBF (by
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer hQBF]
      exact le_normalizer_of_isNormalIn_local hQBnF) (qCoreOf_isPGroup B q)

/-- If `O_q(A) ≠ 1`, its ambient normalizer is exactly the maximal
subgroup `A`. -/
private lemma normalizer_qCoreOf_eq_self_of_ne_bot
    {G : Type u} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G)
    (A : Subgroup G) (hA : IsCoatom A)
    {q : ℕ} (hQne : qCoreOf A q ≠ ⊥) :
    Subgroup.normalizer ((qCoreOf A q : Subgroup G) : Set G) = A := by
  classical
  let P : Subgroup G := qCoreOf A q
  let N : Subgroup G := Subgroup.normalizer (P : Set G)
  have hPnormalA : IsNormalIn P A := qCoreOf_normal_in A q
  have hAleN : A ≤ N := le_normalizer_of_isNormalIn_local hPnormalA
  have hNne_top : N ≠ ⊤ := by
    intro htop
    have hPnormG : P.Normal := (Subgroup.normalizer_eq_top_iff).mp htop
    rcases (haveI := hPnormG; hsimple.eq_bot_or_eq_top_of_normal P) with hbot | htopP
    · exact hQne hbot
    · have hAtop : A = ⊤ := by
        have hTopLeA : (⊤ : Subgroup G) ≤ A := by
          intro x hx
          have hxP : x ∈ P := htopP ▸ hx
          exact (qCoreOf_le A q) (by simpa [P] using hxP)
        exact le_antisymm le_top hTopLeA
      exact hA.1 hAtop
  refine le_antisymm ?_ hAleN
  intro x hx
  by_cases hEq : A = N
  · rw [hEq]
    exact hx
  · have hlt : A < N := lt_of_le_of_ne hAleN (by intro h; exact hEq h)
    have htop := hA.2 N hlt
    exact False.elim (hNne_top htop)

/-- The pointwise product of a subgroup normal in the join with any
subgroup is the join (local normality version). -/
private lemma mul_eq_sup_of_isNormalIn
    {G : Type u} [Group G] (A B : Subgroup G)
    (hA : IsNormalIn A (A ⊔ B)) :
    ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * (B : Set G) := by
  apply le_antisymm
  · intro x hx
    change x ∈ A ⊔ B at hx
    rw [Subgroup.sup_eq_closure] at hx
    refine Subgroup.closure_induction'' ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with hyA | hyB
      · exact Set.mem_mul.mpr ⟨y, hyA, 1, B.one_mem, mul_one y⟩
      · exact Set.mem_mul.mpr ⟨1, A.one_mem, y, hyB, one_mul y⟩
    · intro x hx
      rcases hx with hxA | hxB
      · exact Set.mem_mul.mpr ⟨x⁻¹, A.inv_mem hxA, 1, B.one_mem, mul_one x⁻¹⟩
      · exact Set.mem_mul.mpr ⟨1, A.one_mem, x⁻¹, B.inv_mem hxB, one_mul x⁻¹⟩
    · exact Set.mem_mul.mpr ⟨1, A.one_mem, 1, B.one_mem, one_mul 1⟩
    · intro a b hx hy ha hb
      rcases (Set.mem_mul).1 ha with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
      rcases (Set.mem_mul).1 hb with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
      refine Set.mem_mul.mpr ⟨a₁ * (b₁ * a₂ * b₁⁻¹), ?_, b₁ * b₂, B.mul_mem hb₁ hb₂, ?_⟩
      · exact A.mul_mem ha₁ (hA.2 b₁ (Subgroup.mem_sup_right (S := A) (T := B) hb₁) a₂ ha₂)
      · group
  · intro x hx
    rcases (Set.mem_mul).1 hx with ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.mul_mem_sup ha hb

/-- A `p`-subgroup of a product of a `p`-group and a `q`-group (`p ≠ q`)
which commute lies in the `p`-factor. -/
private lemma le_qCoreOf_of_isPGroup_of_mem_sup
    {G : Type u} [Group G] [Finite G]
    (Q B T : Subgroup G) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hTle : T ≤ Q ⊔ B) (hTp : IsPGroup p T) (hQp : IsPGroup p Q) (hBq : IsPGroup q B)
    (hQnorm : IsNormalIn Q (Q ⊔ B)) (hcomm : ⁅Q, B⁆ = ⊥) :
    T ≤ Q := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hQcB : Q ≤ Subgroup.centralizer (B : Set G) :=
    (Subgroup.commutator_eq_bot_iff_le_centralizer (H₁ := Q) (H₂ := B)).1 hcomm
  have hprod : ((Q ⊔ B : Subgroup G) : Set G) = (Q : Set G) * (B : Set G) :=
    mul_eq_sup_of_isNormalIn Q B hQnorm
  intro t ht
  rcases (Set.mem_mul).1
    (show t ∈ (Q : Set G) * (B : Set G) from hprod ▸ hTle ht) with ⟨a, ha, b, hb, rfl⟩
  have hcomm_ab : Commute a b :=
    ((Subgroup.mem_centralizer_iff.mp (hQcB ha)) b hb).symm
  rcases IsPGroup.iff_orderOf.mp hTp ⟨a * b, ht⟩ with ⟨n, hn⟩
  have hn' : orderOf (a * b) = p ^ n := by
    simpa using (orderOf_injective T.subtype T.subtype_injective ⟨a * b, ht⟩).trans hn
  rcases IsPGroup.iff_orderOf.mp hQp ⟨a, ha⟩ with ⟨m, hm⟩
  have hm' : orderOf a = p ^ m := by
    simpa using (orderOf_injective Q.subtype Q.subtype_injective ⟨a, ha⟩).trans hm
  rcases IsPGroup.iff_orderOf.mp hBq ⟨b, hb⟩ with ⟨k, hk⟩
  have hk' : orderOf b = q ^ k := by
    simpa using (orderOf_injective B.subtype B.subtype_injective ⟨b, hb⟩).trans hk
  have hcop : Nat.Coprime (orderOf a) (orderOf b) := by
    rw [hm', hk']
    exact ((Nat.coprime_primes hp hq).2 hne).pow m k
  have hord : orderOf (a * b) = orderOf a * orderOf b :=
    Commute.orderOf_mul_eq_mul_orderOf_of_coprime hcomm_ab hcop
  have hb1 : b = 1 := by
    by_contra hbne
    have hkpos : k ≠ 0 := by
      intro hk0
      have hb1' : b = 1 := by
        have hbord : orderOf b = 1 := by simpa [hk0] using hk'
        exact (orderOf_eq_one_iff.mp hbord)
      exact hbne hb1'
    have hqdvdb : q ∣ orderOf b := by
      rw [hk']
      exact ⟨q ^ (k - 1), by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hkpos)]⟩
    have hqdvda : q ∣ orderOf (a * b) := by
      rw [hord]
      exact hqdvdb.trans ⟨orderOf a, by rw [mul_comm]⟩
    have hqdvdp : q ∣ p ^ n := by
      rwa [hn'] at hqdvda
    have hqdvdp' : q ∣ p := hq.dvd_of_dvd_pow hqdvdp
    have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqdvdp'
    exact hne hqeq.symm
  simpa [hb1] using ha

/-- The Fitting subgroup is the join of all `O_r(B)` over primes `r`. -/
private lemma fittingSubgroupOf_eq_iSup_qCoreOf_prime
    {G : Type u} [Group G] [Finite G] (B : Subgroup G) :
    fittingSubgroupOf B = ⨆ r : {r : ℕ // r.Prime}, qCoreOf B r.1 := by
  apply le_antisymm
  · rw [fittingSubgroupOf_eq_iSup_qCoreOf B]
    exact iSup_le (fun q => le_iSup
      (f := fun r : {r : ℕ // r.Prime} => qCoreOf B r.1)
      ⟨q.1.1, Nat.prime_of_mem_primeFactors q.1.2⟩)
  · exact iSup_le (fun r => qCoreOf_le_fittingSubgroupOf B r.1 r.2)

/-- The prime divisors of `F(A)` and `F(B)` agree under the 1.6
hypotheses. -/
private lemma mem_primesOfOrder_fittingB_of_mem_primesOfOrder_fittingA
    {G : Type u} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G)
    (A B : Subgroup G) (hA : IsCoatom A) (hB : IsCoatom B) (hne : A ≠ B)
    (hFAB : generalizedFittingSubgroupOf A ≤ B)
    (hFBA : generalizedFittingSubgroupOf B ≤ A)
    {q : ℕ} (hq : q.Prime) (hqA : q ∈ primesOfOrder (fittingSubgroupOf A)) :
    q ∈ primesOfOrder (fittingSubgroupOf B) := by
  have hEB : componentLayerOf B = ⊥ :=
    componentLayerOf_eq_bot_of_pair hsimple B A hB hA hne.symm hFBA hFAB
  have hFstB : generalizedFittingSubgroupOf B = fittingSubgroupOf B := by
    rw [generalizedFittingSubgroupOf, hEB]
    simp
  have hQne : qCoreOf A q ≠ ⊥ := qCoreOf_ne_bot_of_mem_primesOfOrder A hq hqA
  by_contra hqB
  have hQBbot : qCoreOf B q = ⊥ := by
    by_contra hQ'
    exact hqB (mem_primesOfOrder_of_qCoreOf_ne_bot B hq hQ')
  have hQcF : qCoreOf A q ≤ Subgroup.centralizer
      ((fittingSubgroupOf B : Subgroup G) : Set G) := by
    rw [fittingSubgroupOf_eq_iSup_qCoreOf_prime B]
    exact le_centralizer_of_centralizes_iSup (C := qCoreOf A q)
      (X := fun r : {r : ℕ // r.Prime} => qCoreOf B r.1) (by
        intro r
        by_cases hqr : q = r.1
        · have hbot : qCoreOf B r.1 = ⊥ := by simpa [hqr] using hQBbot
          have hcomm : ⁅qCoreOf A q, qCoreOf B r.1⁆ = ⊥ := by
            simp [hbot]
          exact (Subgroup.commutator_eq_bot_iff_le_centralizer
            (H₁ := qCoreOf A q) (H₂ := qCoreOf B r.1)).1 hcomm
        · have hcomm : ⁅qCoreOf A q, qCoreOf B r.1⁆ = ⊥ :=
            qCoreOf_commute_cross A B hq r.2 hqr hFAB hFBA
          exact (Subgroup.commutator_eq_bot_iff_le_centralizer
            (H₁ := qCoreOf A q) (H₂ := qCoreOf B r.1)).1 hcomm)
  have hQleB : qCoreOf A q ≤ B :=
    (qCoreOf_le_fittingSubgroupOf A q hq).trans
      ((le_sup_left : fittingSubgroupOf A ≤ generalizedFittingSubgroupOf A).trans hFAB)
  have hQleF : qCoreOf A q ≤ fittingSubgroupOf B := by
    intro x hx
    have hxC : x ∈ Subgroup.centralizer
        ((generalizedFittingSubgroupOf B : Set G)) := by
      have hx' : x ∈ Subgroup.centralizer ((fittingSubgroupOf B : Set G)) := hQcF hx
      simpa [hFstB] using hx'
    have hxF : x ∈ generalizedFittingSubgroupOf B :=
      (centralizer_intersection_fstar_le_fstar B) ⟨hxC, hQleB hx⟩
    simpa [hFstB] using hxF
  have hQleQF : qCoreOf A q ≤ qCoreOf (fittingSubgroupOf B) q :=
    le_qCoreOf_of_isPGroup_of_le_fitting (fittingSubgroupOf B) (qCoreOf A q) q hq
      hQleF (by
        rw [fittingSubgroupOf_fittingSubgroupOf_eq_self B]
        exact hQleF) (qCoreOf_isPGroup A q)
  have hQleQB : qCoreOf A q ≤ qCoreOf B q :=
    hQleQF.trans (le_of_eq (qCoreOf_fittingSubgroupOf_eq_qCoreOf B q hq))
  exact hQne (le_bot_iff.mp (hQleQB.trans (le_of_eq hQBbot)))

/-- The symmetric direction of the prime-divisor agreement. -/
private lemma mem_primesOfOrder_fittingA_of_mem_primesOfOrder_fittingB
    {G : Type u} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G)
    (A B : Subgroup G) (hA : IsCoatom A) (hB : IsCoatom B) (hne : A ≠ B)
    (hFAB : generalizedFittingSubgroupOf A ≤ B)
    (hFBA : generalizedFittingSubgroupOf B ≤ A)
    {q : ℕ} (hq : q.Prime) (hqB : q ∈ primesOfOrder (fittingSubgroupOf B)) :
    q ∈ primesOfOrder (fittingSubgroupOf A) :=
  mem_primesOfOrder_fittingB_of_mem_primesOfOrder_fittingA
    hsimple B A hB hA hne.symm hFBA hFAB hq hqB

/-- Under the 1.6 hypotheses, `Y_2 := [B, O_p(A), O_p(A)]` lies in
`A ∩ B` (KS 10.1.4, claim `(′′)` for the `Y_2` half). -/
private lemma commutator_double_le_intersection
    {G : Type u} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G)
    (A B : Subgroup G) (hA : IsCoatom A) (hB : IsCoatom B) (hne : A ≠ B)
    (hFAB : generalizedFittingSubgroupOf A ≤ B)
    (hFBA : generalizedFittingSubgroupOf B ≤ A)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (_hpA : p ∈ primesOfOrder (fittingSubgroupOf A))
    (hqA : q ∈ primesOfOrder (fittingSubgroupOf A)) :
    ⁅⁅B, qCoreOf A p⁆, qCoreOf A p⁆ ≤ A ⊓ B := by
  let P : Subgroup G := qCoreOf A p
  let Q : Subgroup G := qCoreOf A q
  let X : Subgroup G := ⁅B, P⁆
  let Y : Subgroup G := ⁅X, P⁆
  let Sp : Subgroup G := ⨆ r : {r : ℕ // r.Prime ∧ r ≠ p}, qCoreOf B r.1
  let Sq : Subgroup G := ⨆ r : {r : ℕ // r.Prime ∧ r ≠ q}, qCoreOf B r.1
  have hPA : P ≤ A := qCoreOf_le A p
  have hQA : Q ≤ A := qCoreOf_le A q
  have hPB : P ≤ B :=
    (qCoreOf_le_fittingSubgroupOf A p hp).trans
      ((le_sup_left : fittingSubgroupOf A ≤ generalizedFittingSubgroupOf A).trans hFAB)
  have hQB : Q ≤ B :=
    (qCoreOf_le_fittingSubgroupOf A q hq).trans
      ((le_sup_left : fittingSubgroupOf A ≤ generalizedFittingSubgroupOf A).trans hFAB)
  have hOpA : qCoreOf B p ≤ A :=
    (qCoreOf_le_fittingSubgroupOf B p hp).trans
      ((le_sup_left : fittingSubgroupOf B ≤ generalizedFittingSubgroupOf B).trans hFBA)
  have hXB : X ≤ B :=
    (Subgroup.commutator_le_sup B P).trans (sup_le (le_rfl : B ≤ B) hPB)
  have hYB : Y ≤ B :=
    (Subgroup.commutator_le_sup X P).trans (sup_le hXB hPB)
  have hEB : componentLayerOf B = ⊥ :=
    componentLayerOf_eq_bot_of_pair hsimple B A hB hA hne.symm hFBA hFAB
  have hFstB : generalizedFittingSubgroupOf B = fittingSubgroupOf B := by
    rw [generalizedFittingSubgroupOf, hEB]
    simp
  have hFleB : fittingSubgroupOf B ≤ B := by
    intro x hx
    rcases (Subgroup.mem_map).1 hx with ⟨f, _hf, rfl⟩
    exact f.2
  have hSpB : IsNormalIn Sp B := by
    dsimp [Sp]
    exact isNormalIn_iSup (fun r : {r : ℕ // r.Prime ∧ r ≠ p} => qCoreOf B r.1) B
      (fun r => qCoreOf_normal_in B r.1)
  have hSqB : IsNormalIn Sq B := by
    dsimp [Sq]
    exact isNormalIn_iSup (fun r : {r : ℕ // r.Prime ∧ r ≠ q} => qCoreOf B r.1) B
      (fun r => qCoreOf_normal_in B r.1)
  have hPcSp : P ≤ Subgroup.centralizer (Sp : Set G) := by
    dsimp [Sp]
    exact le_centralizer_of_centralizes_iSup (C := P)
      (X := fun r : {r : ℕ // r.Prime ∧ r ≠ p} => qCoreOf B r.1) (by
        intro r
        have hcomm : ⁅P, qCoreOf B r.1⁆ = ⊥ :=
          qCoreOf_commute_cross A B hp r.2.1 r.2.2.symm hFAB hFBA
        exact (Subgroup.commutator_eq_bot_iff_le_centralizer
          (H₁ := P) (H₂ := qCoreOf B r.1)).1 hcomm)
  have hQcSq : Q ≤ Subgroup.centralizer (Sq : Set G) := by
    dsimp [Sq]
    exact le_centralizer_of_centralizes_iSup (C := Q)
      (X := fun r : {r : ℕ // r.Prime ∧ r ≠ q} => qCoreOf B r.1) (by
        intro r
        have hcomm : ⁅Q, qCoreOf B r.1⁆ = ⊥ :=
          qCoreOf_commute_cross A B hq r.2.1 r.2.2.symm hFAB hFBA
        exact (Subgroup.commutator_eq_bot_iff_le_centralizer
          (H₁ := Q) (H₂ := qCoreOf B r.1)).1 hcomm)
  have hXcSp : X ≤ Subgroup.centralizer (Sp : Set G) ⊓ B := by
    simpa [X, Subgroup.commutator_comm (H₁ := P) (H₂ := B)] using
      (commutator_le_centralizer_of_le_centralizer_normal
      (X := P) (H := B) (N := Sp) (B := B) hPB (le_rfl : B ≤ B) hSpB hPcSp)
  have hXQcSp : ⁅X, Q⁆ ≤ Subgroup.centralizer (Sp : Set G) ⊓ B :=
    commutator_le_centralizer_of_le_centralizer_normal
      (X := X) (H := Q) (N := Sp) (B := B) hXB hQB hSpB
      (by intro x hx; exact (hXcSp hx).1)
  have hXQcSq : ⁅X, Q⁆ ≤ Subgroup.centralizer (Sq : Set G) ⊓ B :=
    by
      have h' : ⁅Q, X⁆ ≤ Subgroup.centralizer (Sq : Set G) ⊓ B :=
        commutator_le_centralizer_of_le_centralizer_normal
          (X := Q) (H := X) (N := Sq) (B := B) hQB hXB hSqB hQcSq
      simpa [Subgroup.commutator_comm (H₁ := Q) (H₂ := X)] using h'
  have hSpSq : Sp ⊔ Sq = fittingSubgroupOf B := by
    rw [fittingSubgroupOf_eq_iSup_qCoreOf_prime B]
    apply le_antisymm
    · exact sup_le
        (iSup_le (fun r => le_iSup
          (f := fun s : {s : ℕ // s.Prime} => qCoreOf B s.1) ⟨r.1, r.2.1⟩))
        (iSup_le (fun r => le_iSup
          (f := fun s : {s : ℕ // s.Prime} => qCoreOf B s.1) ⟨r.1, r.2.1⟩))
    · exact iSup_le (fun r => by
        by_cases hr : r.1 = p
        · exact (le_iSup
            (f := fun s : {s : ℕ // s.Prime ∧ s ≠ q} => qCoreOf B s.1)
            ⟨r.1, r.2, by rw [hr]; exact hpq⟩).trans
            (le_sup_right : Sq ≤ Sp ⊔ Sq)
        · exact (le_iSup
            (f := fun s : {s : ℕ // s.Prime ∧ s ≠ p} => qCoreOf B s.1)
            ⟨r.1, r.2, hr⟩).trans (le_sup_left : Sp ≤ Sp ⊔ Sq))
  have hXQcF : ⁅X, Q⁆ ≤ Subgroup.centralizer
      ((fittingSubgroupOf B : Subgroup G) : Set G) ⊓ B := by
    intro x hx
    have hx1 : x ∈ Subgroup.centralizer (Sp : Set G) ⊓ B := hXQcSp hx
    have hx2 : x ∈ Subgroup.centralizer (Sq : Set G) ⊓ B := hXQcSq hx
    have hxc : x ∈ Subgroup.centralizer ((Sp ⊔ Sq : Subgroup G) : Set G) :=
      (Subgroup.le_centralizer_sup_of_le_centralizers
        (R := Subgroup.centralizer (Sp : Set G) ⊓ Subgroup.centralizer (Sq : Set G))
        (A := Sp) (B := Sq)
        (by intro y hy; exact hy.1) (by intro y hy; exact hy.2)) ⟨hx1.1, hx2.1⟩
    rw [hSpSq] at hxc
    exact ⟨hxc, hx1.2⟩
  have hXQcZ : ⁅X, Q⁆ ≤
      fittingSubgroupOf B ⊓ Subgroup.centralizer ((fittingSubgroupOf B : Set G)) := by
    intro x hx
    have hxFB : x ∈ fittingSubgroupOf B := by
      have hx' : x ∈ generalizedFittingSubgroupOf B :=
        (centralizer_intersection_fstar_le_fstar B) ⟨(by
          have hx1 := hXQcF hx
          simpa [hFstB] using hx1.1), (hXQcF hx).2⟩
      simpa [hFstB] using hx'
    exact ⟨hxFB, (hXQcF hx).1⟩
  let Z : Subgroup G :=
    fittingSubgroupOf B ⊓ Subgroup.centralizer ((fittingSubgroupOf B : Set G))
  have hZPe : ⁅Z, P⁆ ≤ qCoreOf B p := by
    have h1 : ⁅Z, P⁆ ≤ P := by
      rw [Subgroup.commutator_le]
      intro z hz a ha
      have hzA : z ∈ A :=
        (inf_le_left : Z ≤ fittingSubgroupOf B).trans
          ((le_sup_left : fittingSubgroupOf B ≤ generalizedFittingSubgroupOf B).trans
            hFBA) hz
      have hconj : z * a * z⁻¹ ∈ P := (qCoreOf_normal_in A p).2 z hzA a ha
      exact P.mul_mem hconj (P.inv_mem ha)
    have h2 : ⁅Z, P⁆ ≤ fittingSubgroupOf B := by
      rw [Subgroup.commutator_le]
      intro z hz a ha
      have hzF : z ∈ fittingSubgroupOf B := (inf_le_left : Z ≤ fittingSubgroupOf B) hz
      have haN : a ∈ Subgroup.normalizer ((fittingSubgroupOf B : Set G)) :=
        le_normalizer_of_isNormalIn_local (fittingSubgroupOf_isNormalIn B) (hPB ha)
      have haz : a * z⁻¹ * a⁻¹ ∈ fittingSubgroupOf B :=
        (Subgroup.mem_normalizer_iff.mp haN z⁻¹).1
          ((fittingSubgroupOf B).inv_mem hzF)
      change z * a * z⁻¹ * a⁻¹ ∈ fittingSubgroupOf B
      simpa [mul_assoc] using (fittingSubgroupOf B).mul_mem hzF haz
    exact (le_inf h1 h2).trans (le_qCoreOf_of_isPGroup_of_le_fitting B (P ⊓ fittingSubgroupOf B) p hp
      ((inf_le_left : P ⊓ fittingSubgroupOf B ≤ P).trans hPB) inf_le_right
      (IsPGroup.to_inf_left (qCoreOf_isPGroup A p)))
  have hXQPe : ⁅⁅X, Q⁆, P⁆ ≤ qCoreOf B p :=
    (Subgroup.commutator_mono hXQcZ le_rfl).trans hZPe
  have hPQ : ⁅P, Q⁆ = ⊥ :=
    commutator_eq_bot_of_normal_pgroup_pPrime A p hp P Q hPA (qCoreOf_normal_in A p)
      (qCoreOf_isPGroup A p) hQA (qCoreOf_normal_in A q)
      (coprime_card_of_isPGroup_ne Q hp hq hpq (qCoreOf_isPGroup A q))
  have hYXQ : ⁅⁅X, P⁆, Q⁆ ≤ qCoreOf B p :=
    commutator_three_subgroups_le B (qCoreOf B p) X P Q
      (qCoreOf_normal_in B p) hXB hPB hQB hXQPe hPQ
  have hYQ : ⁅Y, Q⁆ ≤ qCoreOf B p := by
    simpa [Y] using hYXQ
  have hYOp : ⁅Y, qCoreOf B p⁆ ≤ qCoreOf B p := by
    have h : ⁅qCoreOf B p, Y⁆ ≤ qCoreOf B p :=
      (Subgroup.le_normalizer_iff_commutator_le_left (H := Y) (K := qCoreOf B p)).1
        (hYB.trans (le_normalizer_of_isNormalIn_local (qCoreOf_normal_in B p)))
    simpa [Subgroup.commutator_comm (H₁ := qCoreOf B p) (H₂ := Y)] using h
  have hYleND : Y ≤ Subgroup.normalizer ((Q ⊔ qCoreOf B p : Subgroup G) : Set G) := by
    have h1 : ⁅Q ⊔ qCoreOf B p, Y⁆ ≤ qCoreOf B p := by
      apply commutator_sup_le_of_commutator_le_and_normalize
        (A := Q) (B := qCoreOf B p) (C := Y) (D := qCoreOf B p)
      · simpa [Subgroup.commutator_comm (H₁ := Q) (H₂ := Y)] using hYQ
      · simpa [Subgroup.commutator_comm (H₁ := qCoreOf B p) (H₂ := Y)] using hYOp
      · have hcomm : ⁅Q, qCoreOf B p⁆ = ⊥ :=
          qCoreOf_commute_cross A B hq hp hpq.symm hFAB hFBA
        exact ((Subgroup.commutator_eq_bot_iff_le_centralizer
          (H₁ := Q) (H₂ := qCoreOf B p)).1 hcomm).trans
          (Subgroup.centralizer_le_normalizer _)
      · exact (Subgroup.le_normalizer_iff).2 (by
          intro y hy z hz
          exact (qCoreOf B p).mul_mem ((qCoreOf B p).mul_mem hy hz) ((qCoreOf B p).inv_mem hy))
    exact (Subgroup.le_normalizer_iff_commutator_le_left
      (H := Y) (K := Q ⊔ qCoreOf B p)).2
      (h1.trans (le_sup_right : qCoreOf B p ≤ Q ⊔ qCoreOf B p))
  have hQnormD : IsNormalIn Q (Q ⊔ qCoreOf B p) := by
    refine ⟨le_sup_left, ?_⟩
    intro d hd q0 hq0
    exact (qCoreOf_normal_in A q).2 d (sup_le hQA hOpA hd) q0 hq0
  have hYleNQ : Y ≤ Subgroup.normalizer (Q : Set G) := by
    have hfwd : ∀ y : G, y ∈ Y → ∀ x : G, x ∈ Q → y * x * y⁻¹ ∈ Q := by
      intro y hy x hx
      let T : Subgroup G := Q.map (MulAut.conj y).toMonoidHom
      have hTle : T ≤ Q ⊔ qCoreOf B p := by
        intro z hz
        rcases (Subgroup.mem_map).1 hz with ⟨q0, hq0, rfl⟩
        exact (Subgroup.mem_normalizer_iff.mp (hYleND hy) q0).1 (by
          simpa using (le_sup_left : Q ≤ Q ⊔ qCoreOf B p) hq0)
      have hTp : IsPGroup q T :=
        IsPGroup.map (qCoreOf_isPGroup A q) (MulAut.conj y).toMonoidHom
      have hTleQ : T ≤ Q := le_qCoreOf_of_isPGroup_of_mem_sup Q (qCoreOf B p) T
        q p hq hp hpq.symm hTle hTp (qCoreOf_isPGroup A q) (qCoreOf_isPGroup B p)
        hQnormD (qCoreOf_commute_cross A B hq hp hpq.symm hFAB hFBA)
      exact hTleQ (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)
    intro y hy
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · exact hfwd y hy x
    · intro hx
      have hx' : y⁻¹ * (y * x * y⁻¹) * (y⁻¹)⁻¹ ∈ Q :=
        hfwd y⁻¹ (Y.inv_mem hy) (y * x * y⁻¹) hx
      simpa [mul_assoc] using hx'
  have hQne : qCoreOf A q ≠ ⊥ := qCoreOf_ne_bot_of_mem_primesOfOrder A hq hqA
  have hNQ : Subgroup.normalizer (Q : Set G) = A :=
    normalizer_qCoreOf_eq_self_of_ne_bot hsimple A hA hQne
  intro x hx
  exact ⟨hNQ ▸ hYleNQ hx, hYB hx⟩

/-- Normality transports through `subgroupOf`. -/
private lemma isNormal_subgroupOf_of_isNormalIn
    {G : Type u} [Group G] {B H K : Subgroup G} (hK : K ≤ H) (_hH : H ≤ B)
    (hKH : IsNormalIn K H) :
    ((K.subgroupOf B).subgroupOf (H.subgroupOf B)).Normal := by
  exact (Subgroup.normal_subgroupOf_iff (Subgroup.subgroupOf_mono B hK)).mpr (by
    intro x hx y hy
    have hxK : (x : G) ∈ K := (@Subgroup.mem_subgroupOf G _ K B x).mp y
    have hyH : (hx : G) ∈ H := (@Subgroup.mem_subgroupOf G _ H B hx).mp hy
    rw [Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using hKH.2 (hx : G) hyH (x : G) hxK)

/-- A two-step normal chain `K ⊴ H ⊴ B` makes `K` subnormal in `B`. -/
private lemma isSubnormal_of_normal_chain
    {G : Type u} [Group G]
    {B H K : Subgroup G} (hK : K ≤ H) (hH : H ≤ B)
    (hKH : IsNormalIn K H) (hHB : IsNormalIn H B) :
    (K.subgroupOf B).IsSubnormal := by
  refine Subgroup.IsSubnormal.step (K.subgroupOf B) (H.subgroupOf B) ?_ ?_ ?_
  · exact Subgroup.subgroupOf_mono B hK
  · have hHsub : (H.subgroupOf B).IsSubnormal := by
      refine Subgroup.IsSubnormal.step (H.subgroupOf B) (B.subgroupOf B) ?_ ?_ ?_
      · exact Subgroup.subgroupOf_mono B hH
      · simp [Subgroup.subgroupOf_self]
      · exact isNormal_subgroupOf_of_isNormalIn hH le_rfl hHB
    exact hHsub
  · exact isNormal_subgroupOf_of_isNormalIn hK hH hKH

/-- A subnormal `p`-subgroup of `B` lies in `O_p(B)`. -/
private lemma le_qCoreOf_of_isSubnormal_isPGroup
    {G : Type u} [Group G] [Finite G]
    (B S : Subgroup G) (p : ℕ) (hp : p.Prime)
    (hSB : S ≤ B) (hS : (S.subgroupOf B).IsSubnormal) (hSp : IsPGroup p S) :
    S ≤ qCoreOf B p := by
  rcases (Subgroup.IsSubnormal.isSubnormal_iff (G := ↥B) (H := S.subgroupOf B)).1 hS with
    ⟨n, f, hmono, hnorm, hf0, hfn⟩
  have hmain : ∀ i : ℕ, i ≤ n → S ≤ qCoreOf ((f i).map B.subtype) p := by
    intro i hi
    induction i with
    | zero =>
      have hK0 : (f 0).map B.subtype = S := by
        rw [hf0]
        exact Subgroup.map_subgroupOf_eq_of_le hSB
      have hSleK : S ≤ (f 0).map B.subtype := by rw [hK0]
      have hSnorm : IsNormalIn S ((f 0).map B.subtype) := by
        rw [hK0]
        refine ⟨le_rfl, ?_⟩
        intro a ha x hx
        exact S.mul_mem (S.mul_mem ha hx) (S.inv_mem ha)
      exact le_qCoreOf_of_normal_isPGroup ((f 0).map B.subtype) S p hSleK (by
        rw [Subgroup.normal_subgroupOf_iff_le_normalizer hSleK]
        exact le_normalizer_of_isNormalIn_local hSnorm) hSp
    | succ i ih =>
      have hKi : IsNormalIn ((f i).map B.subtype) ((f (i + 1)).map B.subtype) := by
        refine ⟨Subgroup.map_mono (f := B.subtype) (hmono (Nat.le_succ i)), ?_⟩
        intro b hb x hx
        rcases (Subgroup.mem_map).1 hx with ⟨x0, hx0, rfl⟩
        rcases (Subgroup.mem_map).1 hb with ⟨b0, hb0, rfl⟩
        have hconj : b0 * x0 * b0⁻¹ ∈ f i :=
          (Subgroup.normal_subgroupOf_iff (hmono (Nat.le_succ i))).mp (hnorm i)
            x0 b0 hx0 hb0
        exact Subgroup.mem_map.mpr ⟨b0 * x0 * b0⁻¹, hconj, by simp [mul_assoc]⟩
      exact (ih (Nat.le_of_succ_le hi)).trans
        (le_qCoreOf_of_isNormalIn_chain ((f i).map B.subtype) ((f (i + 1)).map B.subtype)
          p hp (qCoreOf_normal_in ((f i).map B.subtype) p) hKi
          (qCoreOf_isPGroup ((f i).map B.subtype) p))
  have hKn : (f n).map B.subtype = B := by
    rw [hfn]
    ext x
    simp
  exact (hmain n (le_rfl : n ≤ n)).trans (le_of_eq (by rw [hKn]))

/-- From `Y_2 ≤ A ∩ B`, the subnormal chain gives `O_p(A) ≤ O_p(B)`
(KS 10.1.4, step after claim `(′′)`). -/
private lemma qCoreOf_le_qCoreOf_of_double_commutator_le
    {G : Type u} [Group G] [Finite G]
    (A B : Subgroup G) (p : ℕ) (hp : p.Prime)
    (hPB : qCoreOf A p ≤ B)
    (hY : ⁅⁅B, qCoreOf A p⁆, qCoreOf A p⁆ ≤ A ⊓ B) :
    qCoreOf A p ≤ qCoreOf B p := by
  set P : Subgroup G := qCoreOf A p with hP
  set X : Subgroup G := ⁅B, P⁆ with hX
  set Y : Subgroup G := ⁅X, P⁆ with hYdef
  set H : Subgroup G := P ⊔ Y with hH
  set M : Subgroup G := P ⊔ X with hM
  have hXB : X ≤ B := by
    rw [hX]
    exact (Subgroup.commutator_le_sup B P).trans (sup_le (le_rfl : B ≤ B) hPB)
  have hYB : Y ≤ B := by
    rw [hYdef]
    exact (Subgroup.commutator_le_sup X P).trans (sup_le hXB hPB)
  have hYleA : Y ≤ A := by
    rw [hYdef, hX, hP]
    exact hY.trans inf_le_left
  have hHleA : H ≤ A := by
    rw [hH]
    exact sup_le (by rw [hP]; exact qCoreOf_le A p) hYleA
  have hMleB : M ≤ B := by
    rw [hM]
    exact sup_le hPB hXB
  have hPH : IsNormalIn P H := by
    refine ⟨by rw [hH]; exact le_sup_left, ?_⟩
    intro h hh p0 hp0
    have hhA : h ∈ A := hHleA hh
    have hp0P : p0 ∈ qCoreOf A p := hP ▸ hp0
    exact (qCoreOf_normal_in A p).2 h hhA p0 hp0P
  have hHX : ⁅H, X⁆ ≤ Y := by
    rw [hH]
    apply commutator_sup_le_of_commutator_le_and_normalize
      (A := P) (B := Y) (C := X) (D := Y)
    · rw [Subgroup.commutator_le]
      intro p hp x hx
      have hmem : ⁅x, p⁆ ∈ ⁅X, P⁆ := Subgroup.commutator_mem_commutator hx hp
      rw [hYdef]
      simpa [commutatorElement_inv] using (⁅X, P⁆).inv_mem hmem
    · exact (Subgroup.le_normalizer_iff_commutator_le_left (H := X) (K := Y)).1
        (Subgroup.normalizer_commutator_ge_left (H₁ := X) (H₂ := P))
    · exact Subgroup.normalizer_commutator_ge_right (H₁ := X) (H₂ := P)
    · exact (Subgroup.le_normalizer_iff).2 (by
        intro y hy z hz
        exact Y.mul_mem (Y.mul_mem hy hz) (Y.inv_mem hy))
  have hXleNH : X ≤ Subgroup.normalizer (H : Set G) := by
    have hXY : ⁅X, H⁆ ≤ Y :=
      (le_of_eq (Subgroup.commutator_comm (H₁ := X) (H₂ := H))).trans hHX
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      have hxh : ⁅x, h⁆ ∈ Y := hXY (Subgroup.commutator_mem_commutator hx hh)
      have hprod : x * h * x⁻¹ = ⁅x, h⁆ * h := by
        rw [commutatorElement_def]
        group
      rw [hprod]
      change ⁅x, h⁆ * h ∈ P ⊔ Y
      exact (P ⊔ Y).mul_mem (Subgroup.mem_sup_right (S := P) (T := Y) hxh) hh
    · intro h'
      have hxinv : x⁻¹ ∈ X := X.inv_mem hx
      have h1 : ⁅x⁻¹, x * h * x⁻¹⁆ ∈ Y := hXY
        (Subgroup.commutator_mem_commutator hxinv h')
      have hprod : x⁻¹ * (x * h * x⁻¹) * (x⁻¹)⁻¹ = ⁅x⁻¹, x * h * x⁻¹⁆ * (x * h * x⁻¹) := by
        rw [commutatorElement_def]
        group
      have hh : x⁻¹ * (x * h * x⁻¹) * (x⁻¹)⁻¹ ∈ H := by
        rw [hprod]
        change ⁅x⁻¹, x * h * x⁻¹⁆ * (x * h * x⁻¹) ∈ P ⊔ Y
        exact (P ⊔ Y).mul_mem (Subgroup.mem_sup_right (S := P) (T := Y) h1) h'
      simpa [mul_assoc] using hh
  have hHM : IsNormalIn H M := by
    refine ⟨?_, ?_⟩
    · rw [hH, hM]
      exact sup_le le_sup_left
        ((Subgroup.commutator_le_sup X P).trans
          (sup_le (le_sup_right : X ≤ P ⊔ X) (le_sup_left : P ≤ P ⊔ X)))
    · have hPleN : P ≤ Subgroup.normalizer ((P ⊔ Y : Subgroup G) : Set G) := by
        exact (le_sup_left : P ≤ P ⊔ Y).trans ((Subgroup.le_normalizer_iff).2 (by
          intro y hy z hz
          exact (P ⊔ Y).mul_mem ((P ⊔ Y).mul_mem hy hz) ((P ⊔ Y).inv_mem hy)))
      rw [hH, hM]
      exact (Subgroup.le_normalizer_iff.mp (sup_le hPleN hXleNH))
  have hBX : ⁅M, B⁆ ≤ X := by
    rw [hM]
    apply commutator_sup_le_of_commutator_le_and_normalize
      (A := P) (B := X) (C := B) (D := X)
    · rw [Subgroup.commutator_le]
      intro p hp b hb
      have hmem : ⁅b, p⁆ ∈ ⁅B, P⁆ := Subgroup.commutator_mem_commutator hb hp
      rw [hX]
      simpa [commutatorElement_inv] using (⁅B, P⁆).inv_mem hmem
    · exact (Subgroup.le_normalizer_iff_commutator_le_left (H := B) (K := X)).1
        (Subgroup.normalizer_commutator_ge_left (H₁ := B) (H₂ := P))
    · exact Subgroup.normalizer_commutator_ge_right (H₁ := B) (H₂ := P)
    · exact (Subgroup.le_normalizer_iff).2 (by
        intro y hy z hz
        exact X.mul_mem (X.mul_mem hy hz) (X.inv_mem hy))
  have hMB : IsNormalIn M B := by
    refine ⟨?_, ?_⟩
    · rw [hM]
      exact sup_le hPB hXB
    · have hBleNM : B ≤ Subgroup.normalizer ((P ⊔ X : Subgroup G) : Set G) := by
        have hBX' : ⁅B, P ⊔ X⁆ ≤ X :=
          (le_of_eq (Subgroup.commutator_comm (H₁ := B) (H₂ := P ⊔ X))).trans hBX
        intro b hb
        rw [Subgroup.mem_normalizer_iff]
        intro m
        constructor
        · intro hm
          have hbm : ⁅b, m⁆ ∈ X := hBX' (Subgroup.commutator_mem_commutator hb hm)
          have hprod : b * m * b⁻¹ = ⁅b, m⁆ * m := by
            rw [commutatorElement_def]
            group
          rw [hprod]
          exact (P ⊔ X).mul_mem (Subgroup.mem_sup_right (S := P) (T := X) hbm) hm
        · intro h'
          have hbInv : b⁻¹ ∈ B := B.inv_mem hb
          have h1 : ⁅b⁻¹, b * m * b⁻¹⁆ ∈ X := hBX'
            (Subgroup.commutator_mem_commutator hbInv h')
          have hprod : b⁻¹ * (b * m * b⁻¹) * (b⁻¹)⁻¹ = ⁅b⁻¹, b * m * b⁻¹⁆ * (b * m * b⁻¹) := by
            rw [commutatorElement_def]
            group
          have hh : b⁻¹ * (b * m * b⁻¹) * (b⁻¹)⁻¹ ∈ P ⊔ X := by
            rw [hprod]
            exact (P ⊔ X).mul_mem (Subgroup.mem_sup_right (S := P) (T := X) h1) h'
          simpa [mul_assoc] using hh
      rw [hM]
      intro b hb m hm
      exact (Subgroup.mem_normalizer_iff.mp (hBleNM hb) m).1 hm
  have hHleB : H ≤ B := by
    rw [hH]
    exact sup_le hPB hYB
  have hHsub : (H.subgroupOf B).IsSubnormal :=
    isSubnormal_of_normal_chain (K := H) (H := M) (B := B)
      hHM.1 hMleB hHM hMB
  have hPsub : (P.subgroupOf B).IsSubnormal := by
    refine Subgroup.IsSubnormal.step (P.subgroupOf B) (H.subgroupOf B) ?_ hHsub ?_
    · exact Subgroup.subgroupOf_mono B (le_sup_left : P ≤ P ⊔ Y)
    · exact isNormal_subgroupOf_of_isNormalIn
        (le_sup_left : P ≤ P ⊔ Y) hHleB hPH
  exact le_qCoreOf_of_isSubnormal_isPGroup B P p hp (by rwa [hP]) hPsub
    (by simpa [hP] using (qCoreOf_isPGroup A p))

/-- Bender (1970), Statement 1.6: if `A` and `B` are distinct maximal
subgroups of a simple group `G` with `F*(A) ≤ B` and `F*(B) ≤ A`, then
`F*(A)` and `F*(B)` are `p`-groups for one common prime `p`.

The assembly is the KS 10.1.4 route implemented by the helpers above:
both layers are trivial, so `F*(A) = F(A)` and `F*(B) = F(B)`; if two
distinct primes divided `|F(A)|`, the double-commutator chain would give
`O_p(A) = O_p(B)`, a nontrivial subgroup normalized by both maximal
subgroups, contradicting simplicity.  Hence `π(F(A))` is empty or a
singleton; in the singleton case every `O_q` with `q ≠ p` vanishes, so
both Fitting subgroups lie in the corresponding `O_p` and are `p`-groups. -/
public theorem bender1970_1_6_maximalSubgroups_pGroups
    {G : Type u} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G)
    (A B : Subgroup G)
    (hA : IsCoatom A) (hB : IsCoatom B) (hne : A ≠ B)
    (hFAB : generalizedFittingSubgroupOf A ≤ B)
    (hFBA : generalizedFittingSubgroupOf B ≤ A) :
    ∃ p : ℕ, p.Prime ∧
      IsPGroup p (generalizedFittingSubgroupOf A) ∧
        IsPGroup p (generalizedFittingSubgroupOf B) := by
  have hEA : componentLayerOf A = ⊥ :=
    componentLayerOf_eq_bot_of_pair hsimple A B hA hB hne hFAB hFBA
  have hEB : componentLayerOf B = ⊥ :=
    componentLayerOf_eq_bot_of_pair hsimple B A hB hA hne.symm hFBA hFAB
  have hFstA : generalizedFittingSubgroupOf A = fittingSubgroupOf A := by
    rw [generalizedFittingSubgroupOf, hEA]
    simp
  have hFstB : generalizedFittingSubgroupOf B = fittingSubgroupOf B := by
    rw [generalizedFittingSubgroupOf, hEB]
    simp
  let S : Set ℕ := primesOfOrder (fittingSubgroupOf A)
  have hsing : ∀ ⦃r s : ℕ⦄, r ∈ S → s ∈ S → r = s := by
    intro r s hr hs
    by_contra hpq
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hsp : s.Prime := Nat.prime_of_mem_primeFactors hs
    have hPB : qCoreOf A r ≤ B :=
      (qCoreOf_le_fittingSubgroupOf A r hrp).trans
        ((le_sup_left : fittingSubgroupOf A ≤ generalizedFittingSubgroupOf A).trans hFAB)
    have hYAB : ⁅⁅B, qCoreOf A r⁆, qCoreOf A r⁆ ≤ A ⊓ B :=
      commutator_double_le_intersection hsimple A B hA hB hne hFAB hFBA
        hrp hsp hpq hr hs
    have hPrB : qCoreOf A r ≤ qCoreOf B r :=
      qCoreOf_le_qCoreOf_of_double_commutator_le A B r hrp hPB hYAB
    have hrB : r ∈ primesOfOrder (fittingSubgroupOf B) :=
      mem_primesOfOrder_fittingB_of_mem_primesOfOrder_fittingA
        hsimple A B hA hB hne hFAB hFBA hrp hr
    have hsB : s ∈ primesOfOrder (fittingSubgroupOf B) :=
      mem_primesOfOrder_fittingB_of_mem_primesOfOrder_fittingA
        hsimple A B hA hB hne hFAB hFBA hsp hs
    have hPA : qCoreOf B r ≤ A :=
      (qCoreOf_le_fittingSubgroupOf B r hrp).trans
        ((le_sup_left : fittingSubgroupOf B ≤ generalizedFittingSubgroupOf B).trans hFBA)
    have hYBA : ⁅⁅A, qCoreOf B r⁆, qCoreOf B r⁆ ≤ B ⊓ A :=
      commutator_double_le_intersection hsimple B A hB hA hne.symm hFBA hFAB
        hrp hsp hpq hrB hsB
    have hBrA : qCoreOf B r ≤ qCoreOf A r :=
      qCoreOf_le_qCoreOf_of_double_commutator_le B A r hrp hPA hYBA
    let P : Subgroup G := qCoreOf A r
    have hPeq : P = qCoreOf B r := by
      dsimp [P]
      exact le_antisymm hPrB hBrA
    have hPne : P ≠ ⊥ := by
      simpa [P] using (qCoreOf_ne_bot_of_mem_primesOfOrder A hrp hr)
    have hPleA : P ≤ A := by
      simpa [P] using (qCoreOf_normal_in A r).1
    have hAleN : A ≤ Subgroup.normalizer (P : Set G) := by
      simpa [P] using le_normalizer_of_isNormalIn_local (qCoreOf_normal_in A r)
    have hBleN : B ≤ Subgroup.normalizer (P : Set G) := by
      have hPnormB : IsNormalIn P B := by
        rw [hPeq]
        exact qCoreOf_normal_in B r
      exact le_normalizer_of_isNormalIn_local hPnormB
    let NG : Subgroup G := Subgroup.normalizer (P : Set G)
    have hNGne_top : NG ≠ ⊤ := by
      intro htop
      have hPnormG : P.Normal := by
        rw [Subgroup.normalizer_eq_top_iff] at htop
        exact htop
      rcases (haveI := hPnormG; hsimple.eq_bot_or_eq_top_of_normal P) with hbot | htopP
      · exact hPne hbot
      · have hAtop : A = ⊤ := by
          have hTopLeA : (⊤ : Subgroup G) ≤ A := by
            intro x hx
            exact hPleA (htopP ▸ hx)
          exact le_antisymm le_top hTopLeA
        exact hA.1 hAtop
    have hNGA : NG ≤ A := by
      by_cases hEq : A = NG
      · rw [hEq]
      · have hlt : A < NG := lt_of_le_of_ne hAleN (fun h => hEq h)
        have htop := hA.2 NG hlt
        exact False.elim (hNGne_top htop)
    have hNGB : NG ≤ B := by
      by_cases hEq : B = NG
      · rw [hEq]
      · have hlt : B < NG := lt_of_le_of_ne hBleN (fun h => hEq h)
        have htop := hB.2 NG hlt
        exact False.elim (hNGne_top htop)
    have hAeqNG : A = NG := le_antisymm hAleN hNGA
    have hBeqNG : B = NG := le_antisymm hBleN hNGB
    exact hne (hAeqNG.trans hBeqNG.symm)
  by_cases hSempty : S = ∅
  · obtain ⟨p, hp, _⟩ := Nat.exists_prime_and_dvd (by norm_num : 3 ≠ 1)
    have hFA : fittingSubgroupOf A = ⊥ := by
      by_contra hFne
      have hFnt : Nontrivial (↥(fittingSubgroupOf A)) :=
        (Subgroup.nontrivial_iff_ne_bot _).2 hFne
      let : Fintype (↥(fittingSubgroupOf A)) := Fintype.ofFinite _
      have hcard : Nat.card (↥(fittingSubgroupOf A)) ≠ 1 := by
        have hc : Fintype.card (↥(fittingSubgroupOf A)) ≠ 1 :=
          ne_of_gt (Fintype.one_lt_card_iff_nontrivial.2 hFnt)
        simpa [Nat.card_eq_fintype_card] using hc
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hcard
      have hqS : q ∈ S :=
        Nat.mem_primeFactors.mpr ⟨hq, hqdvd, Nat.card_pos.ne'⟩
      rw [hSempty] at hqS
      exact hqS.elim
    have hFB : fittingSubgroupOf B = ⊥ := by
      by_contra hFne
      have hFnt : Nontrivial (↥(fittingSubgroupOf B)) :=
        (Subgroup.nontrivial_iff_ne_bot _).2 hFne
      let : Fintype (↥(fittingSubgroupOf B)) := Fintype.ofFinite _
      have hcard : Nat.card (↥(fittingSubgroupOf B)) ≠ 1 := by
        have hc : Fintype.card (↥(fittingSubgroupOf B)) ≠ 1 :=
          ne_of_gt (Fintype.one_lt_card_iff_nontrivial.2 hFnt)
        simpa [Nat.card_eq_fintype_card] using hc
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hcard
      have hqB : q ∈ primesOfOrder (fittingSubgroupOf B) :=
        Nat.mem_primeFactors.mpr ⟨hq, hqdvd, Nat.card_pos.ne'⟩
      have hqA : q ∈ S :=
        mem_primesOfOrder_fittingA_of_mem_primesOfOrder_fittingB
          hsimple A B hA hB hne hFAB hFBA hq hqB
      rw [hSempty] at hqA
      exact hqA.elim
    refine ⟨p, hp, ?_, ?_⟩
    · rw [hFstA, hFA]
      exact IsPGroup.of_bot
    · rw [hFstB, hFB]
      exact IsPGroup.of_bot
  · have hSne : S.Nonempty := Set.ne_empty_iff_nonempty.mp hSempty
    rcases hSne with ⟨p, hpS⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hpB : p ∈ primesOfOrder (fittingSubgroupOf B) :=
      mem_primesOfOrder_fittingB_of_mem_primesOfOrder_fittingA
        hsimple A B hA hB hne hFAB hFBA hp hpS
    have hFpA : IsPGroup p (fittingSubgroupOf A) := by
      have hFleOp : fittingSubgroupOf A ≤ qCoreOf A p := by
        rw [fittingSubgroupOf_eq_iSup_qCoreOf_prime A]
        exact iSup_le (fun r => by
          by_cases hrp : r.1 = p
          · rw [hrp]
          · have hQbot : qCoreOf A r.1 = ⊥ := by
              by_contra hQ
              have hrS : r.1 ∈ S := mem_primesOfOrder_of_qCoreOf_ne_bot A r.2 hQ
              exact hrp (hsing hrS hpS)
            simp [hQbot])
      exact IsPGroup.to_le (qCoreOf_isPGroup A p) hFleOp
    have hFpB : IsPGroup p (fittingSubgroupOf B) := by
      have hFleOp : fittingSubgroupOf B ≤ qCoreOf B p := by
        rw [fittingSubgroupOf_eq_iSup_qCoreOf_prime B]
        exact iSup_le (fun r => by
          by_cases hrp : r.1 = p
          · rw [hrp]
          · have hQbot : qCoreOf B r.1 = ⊥ := by
              by_contra hQ
              have hrS : r.1 ∈ S :=
                mem_primesOfOrder_fittingA_of_mem_primesOfOrder_fittingB
                  hsimple A B hA hB hne hFAB hFBA r.2
                    (mem_primesOfOrder_of_qCoreOf_ne_bot B r.2 hQ)
              exact hrp (hsing hrS hpS)
            simp [hQbot])
      exact IsPGroup.to_le (qCoreOf_isPGroup B p) hFleOp
    refine ⟨p, hp, ?_, ?_⟩
    · rw [hFstA]
      exact hFpA
    · rw [hFstB]
      exact hFpB

end CFSG.GorensteinWalter
