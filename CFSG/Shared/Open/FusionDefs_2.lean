module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.Open.FusionDefs

namespace CFSG.Holt
open CFSG.Open
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem fusionIsSylowIn_of_isSylowOf {p : ℕ} {P K : Subgroup G}
    (h : CFSG.ABGLocalTools.IsSylowOf p P K) : fusionIsSylowIn p P K := by
  obtain ⟨Q, rfl⟩ := h
  refine ⟨Subgroup.map_subtype_le _, Q.isPGroup.map _, fun R hRK hR hQR => ?_⟩
  have hQR' : (Q : Subgroup K) ≤ R.subgroupOf K := fun x hx => hQR ⟨x, hx, rfl⟩
  rw [← Q.maximal_isPGroup.eq_of_ge (hR.comap_of_injective K.subtype K.subtype_injective) hQR']
  exact ((Subgroup.subgroupOf_map_subtype R K).trans (inf_eq_left.mpr hRK)).symm

end CFSG.Holt

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3A6Syl
open CFSG.Open
open CFSG.ABGLocalTools
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isSylowOf_of_fusion {p : ℕ} [Fact p.Prime] {S K : Subgroup G}
    (h : fusionIsSylowIn p S K) : IsSylowOf p S K := by
  obtain ⟨hSK, hS, hmax⟩ := h
  refine ⟨⟨S.subgroupOf K, hS.comap_subtype, fun {Q} hQ hSQ => ?_⟩, ?_⟩
  · have h1 := hmax (Q.map K.subtype) (Subgroup.map_subtype_le Q) (hQ.map K.subtype)
      fun s hs => ⟨⟨s, hSK hs⟩, hSQ (show (⟨s, hSK hs⟩ : K) ∈ S.subgroupOf K from hs), rfl⟩
    rw [← h1]
    exact le_of_eq (Subgroup.comap_map_eq_self_of_injective K.subtype_injective Q).symm
  · show (S.subgroupOf K).map K.subtype = S
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hSK]

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3A6Syl
