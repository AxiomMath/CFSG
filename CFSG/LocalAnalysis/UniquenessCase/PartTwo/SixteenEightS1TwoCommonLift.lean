module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenEightS1TwoCommonBase
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveSeventeen
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenSeven2EighteenCfg2Fix
import CFSG.HardMathSupport.Cooperstein.Coordinator.EightFive.ModuleChief
public import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenThreeS
import CFSG.Shared.LocalAnalysis.UniquenessCase.PartTwo.DefsModule
import CFSG.Shared.LocalAnalysis.UniquenessCase.PartTwo.TwelveSeventeen

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {G : Type} [Group G] [Finite G]

section Abstract

variable {W₁ W₂ : Type} [CommGroup W₁] [CommGroup W₂]

private theorem s16e_twoLf_stable_map {κ : W₁ →* W₂} {A : Subgroup (MulAut W₁)}
    {B : Subgroup (MulAut W₂)}
    (hBA : ∀ b ∈ B, ∃ a ∈ A, ∀ w, κ (a w) = b (κ w)) {J : Subgroup W₁}
    (hJ : StableUnder A J) : StableUnder B (J.map κ) := by
  rintro b hb _ ⟨w, hw, rfl⟩
  obtain ⟨a, ha, hab⟩ := hBA b hb
  exact ⟨a w, hJ a ha w hw, hab w⟩

private theorem s16e_twoLf_lift_irr_abs {κ : W₁ →* W₂} (hκ : Function.Surjective κ)
    {A : Subgroup (MulAut W₁)} {B : Subgroup (MulAut W₂)} (hperf : ⁅A, A⁆ = A)
    (hAB : ∀ a ∈ A, ∃ b ∈ B, ∀ w, κ (a w) = b (κ w))
    (hBA : ∀ b ∈ B, ∃ a ∈ A, ∀ w, κ (a w) = b (κ w))
    (hker : ∀ w, κ w = 1 → w ∈ fixV A) (hfixB : fixV B = ⊥)
    {I : Subgroup W₂} (hI : I ∈ irrSet B) : ∃ J ∈ irrSet A, J.map κ = I := by
  obtain ⟨hcomm, hlt, hstabI, hstabN, hmin⟩ := hI
  have hN : I ⊓ fixV B = ⊥ := by rw [hfixB, inf_bot_eq]
  rw [hN] at hlt hmin
  have hYst : StableUnder A (I.comap κ) := s16e_twoLf_stable_comap hAB hstabI
  have hκY : (I.comap κ).map κ = I := Subgroup.map_comap_eq_self_of_surjective hκ I
  have hJst : StableUnder A (commSub (I.comap κ) A) := s16t3_stableUnder_commSub hYst
  have hκJ : (commSub (I.comap κ) A).map κ = I := by
    rw [s16e_twoLf_commSub_map hAB hBA, hκY, hcomm]
  have hJJ : commSub (commSub (I.comap κ) A) A = commSub (I.comap κ) A :=
    s16c11_v1_commSub_commSub hperf hYst
  set J := commSub (I.comap κ) A with hJdef
  refine ⟨J, ⟨hJJ, ?_⟩, hκJ⟩
  have hNle : J ⊓ fixV A ≤ J := inf_le_left
  refine ⟨lt_of_le_of_ne hNle ?_, hJst, ?_, ?_⟩
  · intro h
    have hJfix : J ≤ fixV A := by
      have : J ≤ J ⊓ fixV A := h.ge
      exact this.trans inf_le_right
    have hJbot : J = ⊥ := by
      rw [← hJJ]
      exact commSub_eq_bot_iff.2 hJfix
    rw [hJbot, Subgroup.map_bot] at hκJ
    rw [← hκJ] at hlt
    exact lt_irrefl _ hlt
  · intro a ha u hu
    have hu2 : u ∈ fixV A := hu.2
    refine ⟨hJst a ha u hu.1, ?_⟩
    show a u ∈ fixV A
    rw [(mem_fixV.1 hu2) a ha]
    exact hu2
  · intro J' hJ' hNJ' hJ'J
    have hBst : StableUnder B (J'.map κ) := s16e_twoLf_stable_map hBA hJ'
    have hle : J'.map κ ≤ I := hκJ ▸ Subgroup.map_mono hJ'J
    rcases hmin _ hBst bot_le hle with h | h
    · left
      refine le_antisymm (fun w hw => ⟨hJ'J hw, hker w ?_⟩ ) hNJ'
      have : κ w ∈ J'.map κ := ⟨w, hw, rfl⟩
      rw [h, Subgroup.mem_bot] at this
      exact this
    · right
      refine le_antisymm hJ'J (fun j hj => ?_)
      have hκj : κ j ∈ J'.map κ := by rw [h, ← hκJ]; exact ⟨j, hj, rfl⟩
      obtain ⟨j', hj', hjj'⟩ := hκj
      have h1 : j * j'⁻¹ ∈ J ⊓ fixV A := by
        refine ⟨J.mul_mem hj (J.inv_mem (hJ'J hj')), hker _ ?_⟩
        rw [map_mul, map_inv, hjj', mul_inv_cancel]
      have h2 : j * j'⁻¹ * j' ∈ J' := J'.mul_mem (hNJ' h1) hj'
      simpa using h2

end Abstract

private theorem s16e_twoLf_fixV (D : Data G) (hx : DataExt D) (h61 : UC6.R6_1 D) (h127 : R127 D)
    (h1214 : F12.R1214 D) {V₀ V L : Subgroup G} (hV : IsElemAbelian 2 V)
    (hset : Setting16 D V₀ V L) (hL : barSub V₀ V hV L ≠ ⊥) (hs : s15 D.M V₀ V hV L = 1)
    {P : s16e_two_NatPred (vStar D.M V₀ V hV L)} (hF : s16e_two_Fam D V₀ V L hV P) :
    fixV (lStar D.M V₀ V hV L) = ⊥ := by
  obtain ⟨J₀, J₁, hN₀, hN₁, hinf, hsup⟩ :=
    s16e_twoCg_summands D hx h61 h127 h1214 hV hset hL hs hF
  exact s16c167_fixV_eq_bot_of_two (hF.natFacts.irr J₀ hN₀).2.2.1 (hF.natFacts.irr J₁ hN₁).2.2.1
    (hF.natFacts.fixV_inf J₀ hN₀) (hF.natFacts.fixV_inf J₁ hN₁) hinf hsup

theorem s16e_two_lift_irr (D : Data G) (hx : DataExt D) (h61 : UC6.R6_1 D) (h127 : R127 D)
    (h1214 : F12.R1214 D) {V₀ V L : Subgroup G} (hV : IsElemAbelian 2 V)
    (hset : Setting16 D V₀ V L) (hL : barSub V₀ V hV L ≠ ⊥) (hs : s15 D.M V₀ V hV L = 1)
    {P : s16e_two_NatPred (vStar D.M V₀ V hV L)} (hF : s16e_two_Fam D V₀ V L hV P) :
    ∀ I ∈ irrSet (lStar D.M V₀ V hV L), ∃ J ∈ irrSet (lBar V₀ V hV L),
      J.map (s15T7Kappa V₀ (v1Sub D.M V₀ V hV L) V hV (s15_Infra_le_v1Sub D.M V₀ V hV L)) = I := by
  intro I hI
  have hh := hset.hyp151
  have hMs₀ : D.M ≤ stabTil V₀ V :=
    le_stabTil hh.hyp125.pairFacts.le_normalizer hh.hyp125.pairFacts.le_normalizer₀
  have hMs₁ := s15_Three_M_le_stabTil_star hh
  have h01 := s15_Infra_le_v1Sub D.M V₀ V hV L
  exact s16e_twoLf_lift_irr_abs (s15_T7_kappa_surjective V₀ _ V hV h01) hF.perfect
    (s16e_twoLf_kappa_AB hV h01 (hh.le.trans hMs₁)) (s16e_twoLf_kappa_BA hV h01 (hh.le.trans hMs₀))
    (fun w hw => s16e_twoLf_kappa_ker D hh hV w hw)
    (s16e_twoLf_fixV D hx h61 h127 h1214 hV hset hL hs hF) hI

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
