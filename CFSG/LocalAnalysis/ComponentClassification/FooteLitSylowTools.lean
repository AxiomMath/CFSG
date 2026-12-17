module

public import CFSG.GroupTheory.ABGLocalTools.CoreLemmas
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.Mathlib.GroupTheory.Nilpotent

public section

namespace CFSG.ComponentClassification.FooteLit

open Subgroup CFSG.ABGLocalTools

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

theorem isSylowOf_of_normalizer_le {T X Y : Subgroup G} (hT : IsSylowOf p T X) (hXY : X ≤ Y)
    (hN : Y ⊓ normalizer (T : Set G) ≤ X) : IsSylowOf p T Y := by
  obtain ⟨T', hT', hTT'⟩ := GH74.Generic.BProg.B2.twoSided_exists_isSylowOf_ge (hT.le.trans hXY) hT.isPGroup
  rcases eq_or_lt_of_le hTT' with h | h
  · rw [h]
    exact hT'
  exfalso
  obtain ⟨x, hxT', hxT, hxN⟩ := RankThree.PartTwo.Late.exists_mem_normalizer_not_mem_of_lt hT'.isPGroup h
  set R := T' ⊓ normalizer (T : Set G) with hR
  have hRX : R ≤ X := fun y hy => hN (mem_inf.mpr ⟨hT'.le (mem_inf.mp hy).1, (mem_inf.mp hy).2⟩)
  have hTR : T ≤ R := le_inf hTT' le_normalizer
  have hRp : IsPGroup p R := hT'.isPGroup.to_le inf_le_left
  have hRT : R = T := hT.eq_of_le hTR hRX hRp
  exact hxT (hRT ▸ mem_inf.mpr ⟨hxT', hxN⟩)

theorem exists_isSylowOf_le_normalizer {T X Y : Subgroup G} (hT : IsSylowOf p T X)
    (hXY : X ≤ Y) (hYX : Y ≤ normalizer (X : Set G)) :
    ∃ P : Subgroup G, IsSylowOf p P Y ∧ T ≤ P ∧ P ≤ normalizer (T : Set G) := by
  obtain ⟨P, hP, hTP⟩ := GH74.Generic.BProg.B2.twoSided_exists_isSylowOf_ge (hT.le.trans hXY) hT.isPGroup
  have h1 : IsSylowOf p (P ⊓ X) X := hP.inf_of_le_normalizer hXY hYX
  have h2 : P ⊓ X = T := hT.eq_of_le (le_inf hTP hT.le) inf_le_right h1.isPGroup
  refine ⟨P, hP, hTP, fun g hg => ?_⟩
  rw [← h2]
  have hgX := hYX (hP.le hg)
  refine mem_normalizer_iff.mpr fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact mem_inf.mpr ⟨mul_mem (mul_mem hg (mem_inf.mp hx).1) (inv_mem hg),
      (mem_normalizer_iff.mp hgX x).mp (mem_inf.mp hx).2⟩
  · have hxP : x ∈ P := by
      have h3 : x = g⁻¹ * (g * x * g⁻¹) * g := by group
      rw [h3]
      exact mul_mem (mul_mem (inv_mem hg) (mem_inf.mp hx).1) hg
    exact mem_inf.mpr ⟨hxP, (mem_normalizer_iff.mp hgX x).mpr (mem_inf.mp hx).2⟩

end CFSG.ComponentClassification.FooteLit
