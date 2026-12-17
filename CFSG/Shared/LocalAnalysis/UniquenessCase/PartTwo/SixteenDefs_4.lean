module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenGlue

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem s16h_sl28_pbb_wSub_inf_centralizer_eq_preTil (D : Data G) {V L : Subgroup G}
    (h : Setting16 D ⊥ V L) :
    wSub ⊥ V h.hyp151.isElemAbelian L ⊓ centralizer (L : Set G) =
      preTil ⊥ V h.hyp151.isElemAbelian
        (commSub ⊤ (lBar ⊥ V h.hyp151.isElemAbelian L) ⊓
          fixV (lBar ⊥ V h.hyp151.isElemAbelian L)) := by
  have hV := h.hyp151.isElemAbelian
  have hMs : D.M ≤ stabTil ⊥ V :=
    le_stabTil h.hyp151.hyp125.pairFacts.le_normalizer h.hyp151.hyp125.pairFacts.le_normalizer₀
  have hL : L ≤ stabTil ⊥ V := h.hyp151.le.trans hMs
  have hmain : wSub ⊥ V hV L ⊓ centralizer (L : Set G) =
      preTil ⊥ V hV (commSub ⊤ (barSub ⊥ V hV L) ⊓ fixV (barSub ⊥ V hV L)) := by
    refine le_antisymm ?_ ?_
    · intro v hv
      have hvW : v ∈ wSub ⊥ V hV L := (Subgroup.mem_inf.1 hv).1
      have hvC : v ∈ centralizer (L : Set G) := (Subgroup.mem_inf.1 hv).2
      have hvV : v ∈ V := preTil_le ⊥ V hV _ hvW
      rw [mem_preTil_iff_of_mem ⊥ V hV _ hvV, Subgroup.mem_inf]
      constructor
      · unfold wSub wTil at hvW
        rwa [mem_preTil_iff_of_mem ⊥ V hV _ hvV] at hvW
      · rw [← mem_preTil_iff_of_mem ⊥ V hV _ hvV,
          s15_Glue_mem_preTil_fixV_iff ⊥ V L hV hL hvV]
        intro e he
        rw [Subgroup.mem_bot]
        have h := (Subgroup.mem_centralizer_iff.1 hvC) e he
        calc e * v * e⁻¹ * v⁻¹ = (v * e) * e⁻¹ * v⁻¹ := by rw [h]
          _ = 1 := by group
    · intro v hv
      have hvV : v ∈ V := preTil_le ⊥ V hV _ hv
      have hmem : mkTil ⊥ V hV (IntMod.mk hV ⟨v, hvV⟩) ∈
          commSub ⊤ (barSub ⊥ V hV L) ⊓ fixV (barSub ⊥ V hV L) :=
        (mem_preTil_iff_of_mem ⊥ V hV _ hvV).1 hv
      rw [Subgroup.mem_inf] at hmem
      rw [Subgroup.mem_inf]
      constructor
      · unfold wSub wTil
        rw [mem_preTil_iff_of_mem ⊥ V hV _ hvV]
        exact hmem.1
      · rw [Subgroup.mem_centralizer_iff]
        intro l hl
        have hfix : v ∈ preTil ⊥ V hV (fixV (barSub ⊥ V hV L)) := by
          rw [mem_preTil_iff_of_mem ⊥ V hV _ hvV]
          exact hmem.2
        rw [s15_Glue_mem_preTil_fixV_iff ⊥ V L hV hL hvV] at hfix
        have h := hfix l hl
        rw [Subgroup.mem_bot] at h
        have h1 : l * v * l⁻¹ = v := mul_inv_eq_one.1 h
        calc l * v = (l * v * l⁻¹) * l := by group
          _ = v * l := by rw [h1]
  simpa [lBar] using hmain

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
