module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec4Statements
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec4ChainMain
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec4Orders

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

theorem asc82Lemma41_of (h38 : Asc82Lemma38) (h311 : Asc82Lemma311) : Asc82Lemma41 := by
  intro G _ _ t L h
  have hLq : ctrQ L = 4585351680 := ctrQ_of_omega7 h.component.isQuasisimple h.omega7
  refine inCStar_of_ctrQ_maximal h.a2 ⟨t, h.involution, h.component⟩ (Or.inl h.inF) ?_
  intro Y hC hYF hdvd
  obtain ⟨y, hy2, hYc⟩ := hC
  have hpos : 0 < ctrQ Y := Nat.card_pos
  have hle : 4585351680 ≤ ctrQ Y := by
    rw [← hLq]
    exact Nat.le_of_dvd hpos hdvd
  rcases ctrQ_cases_of_inFStar hYF with
    ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨hplus, hc⟩ | ⟨hminus, hc⟩ |
      ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
  · rw [hc] at hle; exact absurd hle (by norm_num)
  · rw [hc] at hle; exact absurd hle (by norm_num)
  · rw [hc] at hle; exact absurd hle (by norm_num)
  · rw [hc, hLq]
  · exfalso
    have hFY : InF Y := inF_of_inFStar_of_ctrQ_gt hYF (by rw [hc]; norm_num)
    exact h311 G y Y
      { simple := h.simple, a1 := h.a1, a2 := h.a2, notChev3 := h.notChev3
        involution := hy2, component := hYc, inF := hFY, lBalance := h.lBalance
        kProper := h.kProper, notCat := h.notCat } hplus
  · exfalso
    have hFY : InF Y := inF_of_inFStar_of_ctrQ_gt hYF (by rw [hc]; norm_num)
    exact h38 G y Y
      { simple := h.simple, a1 := h.a1, a2 := h.a2, notChev3 := h.notChev3
        involution := hy2, component := hYc, inF := hFY, lBalance := h.lBalance
        kProper := h.kProper, notCat := h.notCat } hminus
  · rw [hc] at hle; exact absurd hle (by norm_num)
  · rw [hc] at hle; exact absurd hle (by norm_num)
  · rw [hc] at hle; exact absurd hle (by norm_num)
  · rw [hc] at hle; exact absurd hle (by norm_num)

theorem asc82Lemma42_of (h33 : Asc82Lemma33) (h41 : Asc82Lemma41) : Asc82Lemma42 := by
  intro G _ _ t L h P
  exact h33 G t L h.toSec3SettingLB L (h41 G t L h) (Or.inl h.inF) P

end CFSG.OddStandard.SmallF3.Omega
