module

public import CFSG.LocalAnalysis.GorensteinLyons.SteinbergBXCentralizerPushing
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge

public section

namespace CFSG.Quasithin.H13.NQRigid

open Subgroup
open CFSG.ABGLocalTools (IsSylowOf)
open scoped Pointwise commutatorElement

variable {G : Type} [Group G]

theorem subgroupOf_eq_bot_iff_of_le {T L : Subgroup G} (h : T ≤ L) :
    T.subgroupOf L = ⊥ ↔ T = ⊥ := by
  constructor
  · intro h0
    have := congrArg (Subgroup.map L.subtype) h0
    rwa [subgroupOf_map_subtype, inf_of_le_left h, Subgroup.map_bot] at this
  · rintro rfl
    exact bot_subgroupOf L

theorem coe_subgroupOf_mul_of_le {T₀ T₁ T₂ L : Subgroup G} (h₀ : T₀ ≤ L) (h₁ : T₁ ≤ L)
    (h₂ : T₂ ≤ L) (h : (T₀ : Set G) = (T₁ : Set G) * (T₂ : Set G)) :
    ((T₀.subgroupOf L : Subgroup L) : Set L) =
      ((T₁.subgroupOf L : Subgroup L) : Set L) * ((T₂.subgroupOf L : Subgroup L) : Set L) := by
  apply Set.image_injective.mpr L.subtype_injective
  rw [Set.image_mul, ← coe_map, ← coe_map, ← coe_map, subgroupOf_map_subtype,
    subgroupOf_map_subtype, subgroupOf_map_subtype, inf_of_le_left h₀, inf_of_le_left h₁,
    inf_of_le_left h₂, h]

theorem isSylowOf_subgroupOf_iff [Finite G] {p : ℕ} [Fact p.Prime] {T X L : Subgroup G}
    (hT : T ≤ L) (hX : X ≤ L) :
    IsSylowOf p (T.subgroupOf L) (X.subgroupOf L) ↔ IsSylowOf p T X := by
  rw [← CFSG.ABGLocalTools.isSylowOf_map_subtype_iff L, subgroupOf_map_subtype,
    subgroupOf_map_subtype, inf_of_le_left hT, inf_of_le_left hX]

theorem pCore_subgroupOf_of_le {X L : Subgroup G} (hX : X ≤ L) :
    (CFSG.pCore 2 (X.subgroupOf L)).map (X.subgroupOf L).subtype =
      ((CFSG.pCore 2 X).map X.subtype).subgroupOf L := by
  apply map_injective L.subtype_injective
  rw [CFSG.LocalAnalysis.GorensteinLyons.map_subtype_pCore_map, subgroupOf_map_subtype,
    subgroupOf_map_subtype, inf_of_le_left hX, inf_of_le_left ((map_subtype_le _).trans hX)]

end CFSG.Quasithin.H13.NQRigid
