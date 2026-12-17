module

public import CFSG.LocalAnalysis.ZStar
public import CFSG.ClassicalInvolution.LBalance.Glauberman.SylowTools
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.ClassicalInvolution.GlaubermanAut

open CFSG.ABGLocalTools

section ZStarForm

variable {Ω : Type*} [Group Ω]

end ZStarForm

section ZStarForm

variable {Ω : Type} [Group Ω] [Finite Ω]

theorem exists_oddNormal_of_isolated_in_sylow (H T : Subgroup Ω) (hT : IsSylowOf 2 T H) (τ : Ω)
    (hτT : τ ∈ T) (hτ1 : τ ≠ 1) (hτ2 : τ * τ = 1)
    (hiso : ∀ g ∈ H, g⁻¹ * τ * g ∈ T → g⁻¹ * τ * g = τ) :
    ∃ N : Subgroup Ω, N ≤ H ∧ (N.subgroupOf H).Normal ∧ Odd (Nat.card N) ∧
      ∀ g ∈ H, g * τ * g⁻¹ * τ⁻¹ ∈ N := by
  have hτH : τ ∈ H := hT.le hτT
  let t : H := ⟨τ, hτH⟩
  have _ : Fintype H := Fintype.ofFinite H
  have hisolated : ∀ g : H, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t := by
    intro g hg
    have hg' : ((g : Ω) * τ * (g : Ω)⁻¹) * τ = τ * ((g : Ω) * τ * (g : Ω)⁻¹) :=
      congrArg Subtype.val hg
    have hu2 : ((g : Ω) * τ * (g : Ω)⁻¹) * ((g : Ω) * τ * (g : Ω)⁻¹) = 1 := by
      calc ((g : Ω) * τ * (g : Ω)⁻¹) * ((g : Ω) * τ * (g : Ω)⁻¹)
          = (g : Ω) * (τ * τ) * (g : Ω)⁻¹ := by group
        _ = 1 := by rw [hτ2]; group
    set R := Subgroup.closure ({τ, (g : Ω) * τ * (g : Ω)⁻¹} : Set Ω) with hR
    have hRp : IsPGroup 2 R := isPGroup_two_closure_pair hτ2 hu2 hg'.symm
    have hRH : R ≤ H := by
      rw [hR, Subgroup.closure_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact hτH
      · exact H.mul_mem (H.mul_mem g.2 hτH) (H.inv_mem g.2)
    obtain ⟨T', hRT', hT'⟩ := exists_isSylowOf_ge hRp hRH
    obtain ⟨x, hxH, hx⟩ := isSylowOf_exists_conj hT hT'
    have hτR : τ ∈ R := Subgroup.subset_closure (Set.mem_insert _ _)
    have hτ'R : (g : Ω) * τ * (g : Ω)⁻¹ ∈ R :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have e1 : x⁻¹ * τ * x = τ := hiso x hxH ((hx τ).1 (hRT' hτR))
    have hgx : (g : Ω)⁻¹ * x ∈ H := H.mul_mem (H.inv_mem g.2) hxH
    have hu_eq : x⁻¹ * ((g : Ω) * τ * (g : Ω)⁻¹) * x =
        ((g : Ω)⁻¹ * x)⁻¹ * τ * ((g : Ω)⁻¹ * x) := by group
    have e2 : ((g : Ω)⁻¹ * x)⁻¹ * τ * ((g : Ω)⁻¹ * x) = τ := by
      refine hiso _ hgx ?_
      rw [← hu_eq]
      exact (hx _).1 (hRT' hτ'R)
    have e3 : x⁻¹ * ((g : Ω) * τ * (g : Ω)⁻¹) * x = x⁻¹ * τ * x := by
      rw [e1, hu_eq, e2]
    have : (g : Ω) * τ * (g : Ω)⁻¹ = τ :=
      mul_left_cancel (mul_right_cancel e3)
    exact Subtype.ext this
  have ht1 : t ≠ 1 := fun h => hτ1 (congrArg Subtype.val h)
  have ht2 : t * t = 1 := Subtype.ext hτ2
  obtain ⟨N', hN'n, hN'odd, hN'⟩ := CFSG.ZStar.glauberman_zStar H t ht1 ht2 hisolated
  refine ⟨N'.map H.subtype, Subgroup.map_subtype_le N', ?_, ?_, ?_⟩
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
    exact hN'n
  · rw [Subgroup.card_map_of_injective H.subtype_injective]
    exact hN'odd
  · intro g hg
    exact ⟨⟨g, hg⟩ * t * ⟨g, hg⟩⁻¹ * t⁻¹, hN' ⟨g, hg⟩, rfl⟩

end ZStarForm

end CFSG.ClassicalInvolution.GlaubermanAut
