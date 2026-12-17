module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenEightS1TwoCommonBase
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveSeventeen
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenSeven2EighteenCfg2Fix
public import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenThreeS
import CFSG.Shared.LocalAnalysis.UniquenessCase.PartTwo.TwelveSeventeen

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {G : Type} [Group G] [Finite G]

section Abstract

variable {W₁ W₂ : Type} [CommGroup W₁] [CommGroup W₂]

private theorem s16e_twoNi_not_irr_top {κ : W₁ →* W₂} (hκ : Function.Surjective κ)
    {A : Subgroup (MulAut W₁)} {B : Subgroup (MulAut W₂)}
    (hAB : ∀ a ∈ A, ∃ b ∈ B, ∀ w, κ (a w) = b (κ w))
    (hBA : ∀ b ∈ B, ∃ a ∈ A, ∀ w, κ (a w) = b (κ w)) (hfixB : fixV B = ⊥)
    {J₀ : Subgroup W₂} (hJ₀ : StableUnder B J₀) (hbot : J₀ ≠ ⊥) (htop : J₀ ≠ ⊤) :
    (⊤ : Subgroup W₁) ∉ irrSet A := by
  intro h
  obtain ⟨-, -, -, -, hmin⟩ := h
  have hY : StableUnder A (J₀.comap κ) := s16e_twoLf_stable_comap hAB hJ₀
  have hfix : ∀ w ∈ fixV A, κ w = 1 := by
    intro w hw
    have : κ w ∈ fixV B := by
      rw [mem_fixV]
      intro b hb
      obtain ⟨a, ha, hab⟩ := hBA b hb
      rw [← hab, (mem_fixV.1 hw) a ha]
    rw [hfixB, Subgroup.mem_bot] at this
    exact this
  have hle : ⊤ ⊓ fixV A ≤ J₀.comap κ := fun w hw => by
    show κ w ∈ J₀
    rw [hfix w hw.2]
    exact J₀.one_mem
  rcases hmin _ hY hle le_top with h | h
  · apply hbot
    rw [← Subgroup.map_comap_eq_self_of_surjective hκ J₀, h, eq_bot_iff]
    rintro _ ⟨w, hw, rfl⟩
    rw [hfix w hw.2]
    exact Subgroup.one_mem _
  · apply htop
    rw [← Subgroup.map_comap_eq_self_of_surjective hκ J₀, h, Subgroup.map_top,
      MonoidHom.range_eq_top_of_surjective κ hκ]

end Abstract

private theorem s16e_twoNi_fixV (D : Data G) (hx : DataExt D) (h61 : UC6.R6_1 D) (h127 : R127 D)
    (h1214 : F12.R1214 D) {V₀ V L : Subgroup G} (hV : IsElemAbelian 2 V)
    (hset : Setting16 D V₀ V L) (hL : barSub V₀ V hV L ≠ ⊥) (hs : s15 D.M V₀ V hV L = 1)
    {P : s16e_two_NatPred (vStar D.M V₀ V hV L)} (hF : s16e_two_Fam D V₀ V L hV P) :
    fixV (lStar D.M V₀ V hV L) = ⊥ := by
  obtain ⟨J₀, J₁, hN₀, hN₁, hinf, hsup⟩ :=
    s16e_twoCg_summands D hx h61 h127 h1214 hV hset hL hs hF
  exact s16c167_fixV_eq_bot_of_two (hF.natFacts.irr J₀ hN₀).2.2.1 (hF.natFacts.irr J₁ hN₁).2.2.1
    (hF.natFacts.fixV_inf J₀ hN₀) (hF.natFacts.fixV_inf J₁ hN₁) hinf hsup

theorem s16e_two_not_irr_til (D : Data G) (hx : DataExt D) (h61 : UC6.R6_1 D) (h127 : R127 D)
    (h1214 : F12.R1214 D) {V₀ V L : Subgroup G} (hV : IsElemAbelian 2 V)
    (hset : Setting16 D V₀ V L) (hL : barSub V₀ V hV L ≠ ⊥) (hs : s15 D.M V₀ V hV L = 1)
    {P : s16e_two_NatPred (vStar D.M V₀ V hV L)} (hF : s16e_two_Fam D V₀ V L hV P) :
    (⊤ : Subgroup (Vtil V₀ V hV)) ∉ irrSet (lBar V₀ V hV L) := by
  obtain ⟨J₀, J₁, hN₀, hN₁, hinf, hsup⟩ :=
    s16e_twoCg_summands D hx h61 h127 h1214 hV hset hL hs hF
  have hh := hset.hyp151
  have hMs₀ : D.M ≤ stabTil V₀ V :=
    le_stabTil hh.hyp125.pairFacts.le_normalizer hh.hyp125.pairFacts.le_normalizer₀
  have hMs₁ := s15_Three_M_le_stabTil_star hh
  have h01 := s15_Infra_le_v1Sub D.M V₀ V hV L
  have hirr₀ := hF.natFacts.irr J₀ hN₀
  have hirr₁ := hF.natFacts.irr J₁ hN₁
  have hfix := s16e_twoNi_fixV D hx h61 h127 h1214 hV hset hL hs hF
  have hbot₀ : J₀ ≠ ⊥ := by
    have h := hirr₀.2.1
    rw [hfix, inf_bot_eq] at h
    exact h.ne'
  have hbot₁ : J₁ ≠ ⊥ := by
    have h := hirr₁.2.1
    rw [hfix, inf_bot_eq] at h
    exact h.ne'
  have htop : J₀ ≠ ⊤ := by
    intro h
    rw [h, top_inf_eq] at hinf
    exact hbot₁ hinf
  exact s16e_twoNi_not_irr_top (s15_T7_kappa_surjective V₀ _ V hV h01)
    (s16e_twoLf_kappa_AB hV h01 (hh.le.trans hMs₁)) (s16e_twoLf_kappa_BA hV h01 (hh.le.trans hMs₀))
    hfix hirr₀.2.2.1 hbot₀ htop

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
