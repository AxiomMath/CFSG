module

public import CFSG.LocalAnalysis.StandardType.GGTorsionQuot
public import CFSG.LocalAnalysis.StandardType.GGTorsionOrders
import CFSG.LocalAnalysis.StandardType.GGExclNoIso
import CFSG.LocalAnalysis.GLTheoremA.CatA.MILabel
import CFSG.LocalAnalysis.SeitzReduction.F4PilotCatTypeDet

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly CFSG.Open

section TorsionSmallOrd

theorem ggTorsionKnownOver_smallOrd :
    GGTorsionKnownOver fun lab =>
      lab.tag = .twB2 ∨ lab.tag = .B2der ∨ lab.tag = .G2der ∨ lab.tag = .twF4der := by
  intro p X _ _ hX δ J hdat hJ
  obtain ⟨hp, hp2, hδp, hδ1, hcomp, hmark⟩ := hdat
  obtain ⟨lab, hlab, R, _, I, F, θ, -, -, ⟨hP, -⟩, hM⟩ :=
    largeEvenMarking_exists_markedModel hmark
  obtain ⟨hJge, h3J⟩ := ggTorsion_marking_card hJ
  obtain ⟨H, hHne, hJdvdH⟩ := ggTorsion_dvd_proper hX θ hδ1 hcomp.1
  have : Finite R := Finite.of_equiv (X ⧸ Subgroup.center X) θ.toEquiv
  have hHdvdR : Nat.card ↥H ∣ Nat.card R := Subgroup.card_subgroup_dvd_card H
  have hHleR : Nat.card ↥H ≤ Nat.card R :=
    Nat.card_le_card_of_injective H.subtype H.subtype_injective
  have hHneR : Nat.card ↥H ≠ Nat.card R := by
    intro heq
    exact hHne ((Subgroup.card_eq_iff_eq_top H).1 heq)
  have hHltR : Nat.card ↥H < Nat.card R := lt_of_le_of_ne hHleR hHneR
  have hHpos : 0 < Nat.card ↥H := Nat.card_pos
  have hJleH : Nat.card (↥J ⧸ Subgroup.center ↥J) ≤ Nat.card ↥H :=
    Nat.le_of_dvd hHpos hJdvdH
  have hgeH : 17971200 ≤ Nat.card ↥H := hJge.trans hJleH
  obtain ⟨t, l, n⟩ := lab
  dsimp only at hP hlab
  rcases hP with rfl | rfl | rfl | rfl
  ·
    dsimp only [MarkedModel, markTag, markRank, markChar, markDeg] at hM
    have hn : Odd n := by
      dsimp only [LargeEvenInLambda2] at hlab
      exact hlab.2.2.1
    have hR : Nat.card R = ordSuzuki (2 ^ n) := by
      rw [CFSG.SeitzReduction.F4Pilot.card_eq_evenLieOrder hM]
      rfl
    have h3R : 3 ∣ Nat.card R := dvd_trans h3J (dvd_trans hJdvdH hHdvdR)
    rw [hR] at h3R
    exact LocalAnalysis.UniquenessCase.UC22.MinDegLow.three_not_dvd_ordSuzuki_two_pow hn h3R
  ·
    have hR : Nat.card R = 360 :=
      ggMarkedModel_card_b2der (lab := ⟨.B2der, l, n⟩) rfl hM
    omega
  ·
    have hR : Nat.card R = 6048 :=
      CFSG.LocalAnalysis.GLTheoremA.MI.card_markedModel_g2der (lab := ⟨.G2der, l, n⟩) rfl hM
    omega
  ·
    have hR : Nat.card R = ordTits :=
      CFSG.LocalAnalysis.GLTheoremA.MI.card_markedModel_twF4der
        (lab := ⟨.twF4der, l, n⟩) rfl hM
    have hord : ordTits = 17971200 := by norm_num [ordTits]
    omega

end TorsionSmallOrd

end CFSG.StandardType
