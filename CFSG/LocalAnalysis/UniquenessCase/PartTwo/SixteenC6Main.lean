module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC6Rank
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC6NonSing
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC6Sing
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC6Comm
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC6U4Over

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.RankThree.PartOne (IsStronglyPEmbedded)

variable {G : Type} [Group G] [Finite G]

theorem s168e3_false_of_case163_6
    {D : Data G} {V₀ V L : Subgroup G} {hV : IsElemAbelian 2 V}
    (c : S168e3Ctx D V₀ V L hV) (h924 : R9_24X D)
    (hc : Case163_6 D V₀ V hV L) : False := by
  have hS : Sect16 D V₀ V L hV := ⟨c.setting, c.ne, c.conc⟩
  have h3sig : 3 ∈ D.sig := by rw [hc.2.2.2.1]; rfl
  have hH : Hyp125 D V₀ V := c.setting.hyp16.hyp125
  have hMn : D.M ≤ normalizer (V : Set G) := hH.pairFacts.le_normalizer
  have hwT : wTil V₀ V hV L = ⊤ := wTil_eq_top_of_case163_2 c.conc hc.2.2.1
  have hNat : NatOmegaMinus (lBar V₀ V hV L) ⊤ ⊥ 6 3 := by
    have h := hc.2.1
    rwa [hwT] at h
  obtain ⟨F, hFfield, hFfin, b, c₀, hF, hirr, ε, ψ, hcoords⟩ :=
    S18.exists_natCoords_of_natOmegaMinus hNat
  let := hFfield
  let := hFfin
  let co : S16c6Coords V₀ V L hV :=
    { F := F, b := b, c := c₀, card_eq := by rw [hF], irr := hirr, ε := ε, ψ := ψ,
      coords := hcoords }
  have h129 : R129_1 D := r129_1_of_r127 D c.std.h127
  refine h129 V₀ V hH (s15_FiveTen_isTI_of_uniqueMax D hV hMn fun w hw hw1 => ?_)
  by_cases hw0 : w ∈ V₀
  · exact s16c34_uniqueMax_of_pRank D c.std.h61 h3sig inf_le_left
      (s16c6_v0_rank D hS hc hw hw1 hw0)
  · have hne1 : mkTil V₀ V hV (IntMod.mk hV ⟨w, hw⟩) ≠ 1 := by
      intro h
      have h' : mkTil V₀ V hV (IntMod.mk hV ⟨w, hw⟩) = mkTil V₀ V hV 1 := h.trans (map_one _).symm
      rw [mkTil_eq_iff] at h'
      have h'' : w * (1 : G)⁻¹ ∈ V₀ := h'
      exact hw0 (by simpa using h'')
    by_cases hQ : StatedQuadMinus 3 co.F co.b co.c (co.vec w hw) = 0
    · obtain ⟨K, P, X, hK, hKN, hU, hP, hX, hL2, hXp, hXle⟩ :=
        s16c6_singular_lift D c.std hS hc co hw ⟨hne1, hQ⟩
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hSP : IsStronglyPEmbedded 3 D.M :=
        UC6S846.sp_of_mem_sig c.std.hSg (UC6S846.not_solvable_of_mem_calC hK) h3sig
      have hcomm := s16c6_comm D hK hKN (n := 3) (by norm_num) hU
        (fun {_ _ _} hP' hX' hL2' hXR' => s16c6_u4_overgroup (by norm_num) hU hP' hX' hL2' hXR')
        hP hX hL2 hXp
      exact s16_TI_uniqueMax_of_le D.maxLocal hXle inf_le_left
        (h924 K P X 3 hK hKN (by norm_num) hU hP hX hL2 hXp hcomm hSP)
    · exact s16c34_uniqueMax_of_pRank D c.std.h61 h3sig inf_le_left
        (s16c6_nonsing_rank D c.std hS hc co hw hQ)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
