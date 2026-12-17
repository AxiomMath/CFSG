module

public import CFSG.LocalAnalysis.WeakClosure81.SevenKDefs
public import CFSG.Quasithin.Background.Ordering

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem barSub_conjClosure_le_normalClosure {K A : Subgroup G} (hAK : A ≤ K)
    {X : Type} [Group X] (φ : ↥K →* X) :
    SevenK.barSub K φ (CFSG.Quasithin.conjClosure A K) ≤
      Subgroup.normalClosure ((SevenK.barSub K φ A : Subgroup X) : Set X) := by
  let N : Subgroup X := Subgroup.normalClosure ((SevenK.barSub K φ A : Subgroup X) : Set X)
  have hNnorm : N.Normal := Subgroup.normalClosure_normal
  have hNle : SevenK.barSub K φ A ≤ N := Subgroup.le_normalClosure
  have hL : CFSG.Quasithin.conjClosure A K ≤ (N.comap φ).map K.subtype := by
    refine CFSG.Quasithin.conjClosure_le fun h hh a ha => ?_
    let hK : ↥K := ⟨h, hh⟩
    let aK : ↥K := ⟨a, hAK ha⟩
    have hφa : φ aK ∈ N := hNle (SevenK.mem_barSub.mpr ⟨aK, ha, rfl⟩)
    have hconj : φ hK * φ aK * (φ hK)⁻¹ ∈ N := hNnorm.conj_mem (φ aK) hφa (φ hK)
    refine Subgroup.mem_map.mpr ⟨hK * aK * hK⁻¹, ?_, rfl⟩
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact hconj
  calc SevenK.barSub K φ (CFSG.Quasithin.conjClosure A K)
      = ((CFSG.Quasithin.conjClosure A K).subgroupOf K).map φ := rfl
    _ ≤ (((N.comap φ).map K.subtype).subgroupOf K).map φ :=
        Subgroup.map_mono (Subgroup.subgroupOf_mono K hL)
    _ = (N.comap φ).map φ := by
        rw [← Subgroup.comap_subtype ((N.comap φ).map K.subtype) K,
          Subgroup.comap_map_eq_self_of_injective K.subtype_injective]
    _ ≤ N := Subgroup.map_comap_le φ N

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81.DichCfg
open CFSG.Quasithin
open Subgroup
open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G] {V : Subgroup G} {H : Subgroup G} {X : Type} [Group X] {φ : ↥(conjClosure V H) →* X}

omit [Finite G] in
public theorem w16q_barSub_conjSubgroup {K : Subgroup G} {X : Type} [Group X]
    (φ : ↥K →* X) (A : Subgroup G) (k : ↥K) :
    SevenK.barSub K φ (conjSubgroup A (k : G)) =
      conjSubgroup (SevenK.barSub K φ A) (φ k) := by
  ext x
  rw [mem_conjSubgroup_iff, SevenK.mem_barSub, SevenK.mem_barSub]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨k * y * k⁻¹, ?_, ?_⟩
    · have hy' : (k : G) * (y : G) * (k : G)⁻¹ ∈ A := mem_conjSubgroup_iff.mp hy
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using hy'
    · rw [map_mul, map_mul, map_inv]
  · rintro ⟨a, ha, haφ⟩
    refine ⟨k⁻¹ * a * k, ?_, ?_⟩
    · rw [mem_conjSubgroup_iff]
      have hco : (k : G) * ((k⁻¹ * a * k : ↥K) : G) * (k : G)⁻¹ = (a : G) := by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
        group
      rw [hco]
      exact ha
    · rw [map_mul, map_mul, map_inv, haφ]
      group

end CFSG.LocalAnalysis.WeakClosure81.DichCfg
