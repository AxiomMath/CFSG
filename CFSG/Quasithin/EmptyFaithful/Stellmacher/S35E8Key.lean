module

public import CFSG.Quasithin.EmptyFaithful.SzF53MSecA
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.EmptyFaithful.Stellmacher.S34Mod2
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.Index
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits CFSG.Quasithin.F7
open CFSG.Quasithin.F53Mod
open scoped commutatorElement

namespace F53.Stellmacher

open CosetGeom F53 Equiv

namespace S35.E8

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem relIndex_le_two_of_cover {F W : Subgroup G} {g : G} (hg : g ∈ W)
    (h : ∀ w ∈ W, w ∈ F ∨ g⁻¹ * w ∈ F) : F.relIndex W ≤ 2 := by
  unfold Subgroup.relIndex Subgroup.index
  let f : Bool → ↥W ⧸ F.subgroupOf W := fun b => if b then QuotientGroup.mk ⟨g, hg⟩
    else QuotientGroup.mk 1
  have hf : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H w =>
      rcases h w.1 w.2 with h1 | h1
      · refine ⟨false, ?_⟩
        simp only [f, Bool.false_eq_true, ↓reduceIte]
        rw [QuotientGroup.eq]
        simpa [Subgroup.mem_subgroupOf] using h1
      · refine ⟨true, ?_⟩
        simp only [f, ↓reduceIte]
        rw [QuotientGroup.eq]
        exact h1
  have := Nat.card_le_card_of_surjective f hf
  simpa using this


theorem secIdx_le_two {L W Zp Y : Subgroup G} {x : G} (hWL : W ≤ Subgroup.normalizer (L : Set G))
    (hxL : x ∈ Subgroup.normalizer (L : Set G)) (hxW : x ∈ Subgroup.normalizer (W : Set G))
    (hLW : L ≤ W) (hZpL : Zp ≤ Subgroup.normalizer (L : Set G)) (hZp : Nat.card Zp = 2)
    (hmain : ∀ y ∈ Y, y ∈ W → x * y * x⁻¹ * y⁻¹ ∈ Zp ⊔ L)
    (hcase : (Zp ⊓ W = ⊥ ∧ (Y ⊓ W).relIndex W ≤ 2) ∨ W ≤ Y) :
    secIdx (Subgroup.zpowers x) L W ≤ 2 := by
  have hmem : ∀ z, z ∈ fixSecIn (Subgroup.zpowers x) L W ↔ z ∈ W ∧ x * z * x⁻¹ * z⁻¹ ∈ L :=
    fun z => mem_fixSecIn_zpowers_iff hWL hxL
  have hcomW : ∀ y ∈ W, x * y * x⁻¹ * y⁻¹ ∈ W := fun y hy => by
    have h1 : x * y * x⁻¹ ∈ W := (Subgroup.mem_normalizer_iff.mp hxW y).mp hy
    exact W.mul_mem h1 (W.inv_mem hy)
  rcases hcase with ⟨hZW, hidx⟩ | hWY
  ·
    have hle : Y ⊓ W ≤ fixSecIn (Subgroup.zpowers x) L W := by
      intro y hy
      rw [hmem]
      refine ⟨hy.2, ?_⟩
      obtain ⟨z, hz, l, hl, hu⟩ := mem_sup_decomp hZpL (hmain y hy.1 hy.2)
      have hzW : z ∈ W := by
        have : z = (x * y * x⁻¹ * y⁻¹) * l⁻¹ := by rw [hu]; group
        rw [this]
        exact W.mul_mem (hcomW y hy.2) (W.inv_mem (hLW hl))
      have hz1 : z = 1 := by
        have : z ∈ Zp ⊓ W := ⟨hz, hzW⟩
        rw [hZW] at this
        exact Subgroup.mem_bot.mp this
      rw [hu, hz1, one_mul]
      exact hl
    unfold secIdx
    refine le_trans ?_ hidx
    exact Subgroup.relIndex_le_of_le_left hle (Stroth.s1_relIndex_ne_zero _ _)
  · have hu : ∀ w ∈ W, ∀ w₁ ∈ W, x * w * x⁻¹ * w⁻¹ ∉ L → x * w₁ * x⁻¹ * w₁⁻¹ ∉ L →
        (x * w₁ * x⁻¹ * w₁⁻¹)⁻¹ * (x * w * x⁻¹ * w⁻¹) ∈ L := by
      intro w hw w₁ hw₁ h1 h2
      obtain ⟨z, hz, l, hl, hzl⟩ := mem_sup_decomp hZpL (hmain w (hWY hw) hw)
      obtain ⟨z₁, hz₁, l₁, hl₁, hzl₁⟩ := mem_sup_decomp hZpL (hmain w₁ (hWY hw₁) hw₁)
      have hz1 : z ≠ 1 := fun h => h1 (by rw [hzl, h, one_mul]; exact hl)
      have hz11 : z₁ ≠ 1 := fun h => h2 (by rw [hzl₁, h, one_mul]; exact hl₁)
      have := eq_of_card_two hZp hz hz₁ hz1 hz11
      subst this
      rw [hzl, hzl₁]
      have e : (z * l₁)⁻¹ * (z * l) = l₁⁻¹ * l := by group
      rw [e]
      exact L.mul_mem (L.inv_mem hl₁) hl
    by_cases hF : W ≤ fixSecIn (Subgroup.zpowers x) L W
    · unfold secIdx
      rw [Subgroup.relIndex_eq_one.mpr hF]
      norm_num
    · obtain ⟨w₁, hw₁, hw₁F⟩ := Set.not_subset.mp hF
      unfold secIdx
      refine relIndex_le_two_of_cover hw₁ fun w hw => ?_
      by_cases hwF : w ∈ fixSecIn (Subgroup.zpowers x) L W
      · exact Or.inl hwF
      right
      have hw1 : x * w * x⁻¹ * w⁻¹ ∉ L := fun h => hwF ((hmem w).mpr ⟨hw, h⟩)
      have hw2 : x * w₁ * x⁻¹ * w₁⁻¹ ∉ L := fun h => hw₁F ((hmem w₁).mpr ⟨hw₁, h⟩)
      rw [hmem]
      refine ⟨W.mul_mem (W.inv_mem hw₁) hw, ?_⟩
      have h3 := hu w hw w₁ hw₁ hw1 hw2
      have e : x * (w₁⁻¹ * w) * x⁻¹ * (w₁⁻¹ * w)⁻¹ =
          w₁⁻¹ * ((x * w₁ * x⁻¹ * w₁⁻¹)⁻¹ * (x * w * x⁻¹ * w⁻¹)) * w₁⁻¹⁻¹ := by group
      rw [e]
      exact (Subgroup.mem_normalizer_iff.mp (hWL (W.inv_mem hw₁)) _).mp h3

end S35.E8

end F53.Stellmacher

end CFSG.Quasithin
