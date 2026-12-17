module

public import CFSG.Blueprint.SourceClassicalTransport
public import CFSG.CGT.PushingUpLit.Transport
public import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
public import CFSG.HardMathSupport.Solomon.Coordinator.InndiagProxy
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54
public import CFSG.LocalAnalysis.AGLEmbedding.SeitzEqTwo.DescentE
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.LocalAnalysis.SeitzReduction.EPilotPosition
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5RowSL4
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154Table
public import CFSG.Quasithin.EmptyFaithful.T1515C4Mod
public import CFSG.RankThree.PartTwo.KFacts.KS21Mult
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels
import CFSG.Shared.Quasithin.Background.HSL

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Quasithin.H CFSG.Open Subgroup

variable {W : Type} [CommGroup W] [Finite W]

theorem s16h_sl4_natNorm_elemAbelian_one {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 4) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    {D : Subgroup (MulAut (StdMod (Fin 2) K))}
    (hDN : D ≤ natNorm (CFSG.Assembly.LowTwoRank.StatedSL 2 K))
    (hD : IsElemAbelian q D) :
    Nat.card D ≤ q := by
  obtain ⟨-, hdiv⟩ := s16h_sl4_natNorm_lin_dvd hK hq hq2 hDN hD
  have : Fact q.Prime := ⟨hq⟩
  have hpg : IsPGroup q D := CFSG.Open.IsElemAbelian.isPGroup hD
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hpg
  rw [hk] at hdiv ⊢
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0, pow_zero]
    exact hq.one_le
  · have hdvd : q ∣ 180 := dvd_trans (dvd_pow_self q hkpos.ne') hdiv
    have hq5 : q = 5 := by
      have h180 : (180 : ℕ) = 2 ^ 2 * (3 ^ 2 * 5) := by norm_num
      rw [h180] at hdvd
      rcases hq.dvd_mul.mp hdvd with h2 | h'
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (hq.dvd_of_dvd_pow h2)) hq2
      · rcases hq.dvd_mul.mp h' with h3 | h5
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
            (hq.dvd_of_dvd_pow h3)) hq3
        · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h5
    have hk1 : k = 1 := by
      by_contra hk1
      have hk2 : 2 ≤ k := by omega
      have h25 : 25 ∣ 180 := by
        rw [hq5] at hdiv
        exact dvd_trans (pow_dvd_pow 5 hk2) hdiv
      norm_num at h25
    rw [hq5, hk1, pow_one]

theorem s16h_sl4_row_block_bound_one {A L : Subgroup (MulAut W)} {t : MulAut W}
    (hc : s16h_H5Cfg A L t)
    (hrow : s16h_H5RowSL2 L (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L) 2)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    s16h_BlockBound A L q 1 := by
  intro E hE hEab
  obtain ⟨K, hKf, hKfin, hKcard, D, hDN, hDab, hcard⟩ :=
    s16h_H5_row_SL2_four_bridge hc hrow hq hq2 hE hEab
  let : Field K := hKf
  let : Finite K := hKfin
  have hDle : Nat.card D ≤ q :=
    s16h_sl4_natNorm_elemAbelian_one hKcard hq hq2 hq3 hDN hDab
  rw [hcard] at hDle
  have hEU : E ≤ stabSub (commSub ⊤ L) := fun e he =>
    s16h_zresGroup_commSub_stab (Subgroup.mem_inf.mp (hE he)).2
  rw [← card_autSub_mul (A := E) (U := commSub ⊤ L) hEU]
  exact Nat.mul_le_mul_right _ (by simpa using hDle)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
