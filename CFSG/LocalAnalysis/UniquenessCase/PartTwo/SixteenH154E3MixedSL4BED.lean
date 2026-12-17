module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenSeven2TwentyTwoSwapPair
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem s16h_sl4be_imgTil_inf {V A B : Subgroup G} (hV : IsElemAbelian 2 V) (_hA : A ≤ V)
    (_hB : B ≤ V) :
    imgTil ⊥ V hV (A ⊓ B) = imgTil ⊥ V hV A ⊓ imgTil ⊥ V hV B := by
  ext q
  rw [mem_imgTil, Subgroup.mem_inf, mem_imgTil, mem_imgTil]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  · rintro ⟨⟨x, hxA, hxq⟩, ⟨y, hyB, hyq⟩⟩
    have hxy : x = y := s16c167_mkTil_bot_injective hV (hxq.trans hyq.symm)
    exact ⟨x, ⟨hxA, hxy ▸ hyB⟩, hxq⟩

omit [Finite G] in
theorem s16h_sl4be_preTil_fixV {V L : Subgroup G} (hV : IsElemAbelian 2 V)
    (hL : L ≤ stabTil ⊥ V) :
    preTil ⊥ V hV (fixV (lBar ⊥ V hV L)) = V ⊓ centralizer (L : Set G) := by
  have hfix := s16h_sl4be_fixV_barSub (W := L) hV hL
  refine le_antisymm ?_ ?_
  · intro g hg
    have hgV : g ∈ V := preTil_le ⊥ V hV _ hg
    rw [Subgroup.mem_inf]
    refine ⟨hgV, ?_⟩
    have hmk : mkTil ⊥ V hV (IntMod.mk hV ⟨g, hgV⟩) ∈ fixV (lBar ⊥ V hV L) :=
      (mem_preTil_iff_of_mem ⊥ V hV _ hgV).1 hg
    change mkTil ⊥ V hV (IntMod.mk hV ⟨g, hgV⟩) ∈ fixV (barSub ⊥ V hV L) at hmk
    rw [hfix] at hmk
    obtain ⟨y, hy, hyx⟩ := (mem_imgTil ⊥ V hV _ _).1 hmk
    have : y = IntMod.mk hV ⟨g, hgV⟩ := s16c167_mkTil_bot_injective hV hyx
    rw [this] at hy
    rw [Subgroup.mem_centralizer_iff]
    intro l hl
    exact Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 hy).2 l hl
  · intro g hg
    obtain ⟨hgV, hgC⟩ := Subgroup.mem_inf.1 hg
    rw [mem_preTil_iff_of_mem ⊥ V hV _ hgV,
      show lBar ⊥ V hV L = barSub ⊥ V hV L from rfl, hfix, mem_imgTil]
    exact ⟨IntMod.mk hV ⟨g, hgV⟩, Subgroup.mem_inf.2 ⟨hgV, hgC⟩, rfl⟩

omit [Finite G] in
theorem s16h_sl4be_imgTil_wSub_inf_cent {V L : Subgroup G} (hV : IsElemAbelian 2 V)
    (hL : L ≤ stabTil ⊥ V) :
    imgTil ⊥ V hV (wSub ⊥ V hV L ⊓ centralizer (L : Set G)) =
      wTil ⊥ V hV L ⊓ fixV (lBar ⊥ V hV L) := by
  have hwSub_le : wSub ⊥ V hV L ≤ V := preTil_le ⊥ V hV _
  have hsub : wSub ⊥ V hV L ⊓ centralizer (L : Set G) =
      wSub ⊥ V hV L ⊓ (V ⊓ centralizer (L : Set G)) := by
    rw [← inf_assoc, inf_of_le_left hwSub_le]
  rw [hsub, ← s16h_sl4be_preTil_fixV hV hL, wSub]
  rw [← s16c167_preTil_inf, imgTil_preTil]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
