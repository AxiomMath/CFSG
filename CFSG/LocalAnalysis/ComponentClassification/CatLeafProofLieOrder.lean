module

public import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofLieOrderArith
public import CFSG.GH74.Orders.LieType
public import CFSG.Timmesfeld.Orders.Classical
public import CFSG.Timmesfeld.Orders.Exceptional
public import CFSG.LieType.Ree.LargeReeModelSchreier
public import CFSG.RankThree.SteinbergR3ELargeReeOrder
public import CFSG.Sporadic.Schreier.TitsOuter
import CFSG.Mathlib.Algebra.Ring.Parity

public section

namespace CFSG.ComponentClassification.CatLeafProof

open CFSG CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.Open CFSG.ComponentClassification.CatLeaf

theorem card_of_reeTitsModel_twistedF4
    {G : Type} [Group G] {f : ℕ} (h : ReeTitsModel G .twistedF4 2 f) :
    Nat.card G = ordTwistedF4 (2 ^ f) := by
  have hS := CFSG.LieType.Ree.ReeTag.large_Ree_model_Schreier G 2 f h
  obtain ⟨-, a, hfa, hmodel⟩ := h
  subst hfa
  obtain ⟨K, _, _, hK, ⟨e⟩⟩ := hmodel
  have : Fintype K := Fintype.ofFinite K
  have : CharP K CFSG.LieType.Ree.ReeTag.F4.prime := charP_of_card_eq_prime_pow
    (f := 2 * a + 1) (by
      rw [← Nat.card_eq_fintype_card, hK]
      rfl)
  obtain ⟨E⟩ := hS.2.2.2.2.2 a K rfl hK ⟨e⟩
  have hord :=
    (CFSG.RankThree.LargeReeOrder.large_Ree_exact_native_order_and_prime_factor_exhaustion a K
      hK).1
  rw [Nat.card_congr E.toEquiv, hord, ordTwistedF4]
  set q := 2 ^ (2 * a + 1) with hq
  have h1 : 1 ≤ q := Nat.one_le_two_pow
  have h2 : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
  have h3 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ (by omega)
  zify [h1, h2, h3, h4]
  ring

theorem card_eq_lieOrder
    {X : Type} [Group X] {t : StatedLieTag} {n p f : ℕ} (hadm : StatedLieAdmissible t n p f)
    (h : LieModel X t n p f) :
    Nat.card X = lieOrderNumerator t n (p ^ f) / lieOrderDivisor t n (p ^ f) := by
  have hp : p.Prime := hadm.1
  have hf : 1 ≤ f := hadm.2.1
  cases t
  case PSL =>
    obtain ⟨-, -, hn, -, -⟩ := hadm
    rw [GH74.card_of_lieModel_PSL (by omega) h, ordA, Nat.sub_add_cancel (by omega : 1 ≤ n),
      mul_comm (n - 1) n]
    rfl
  case PSU =>
    obtain ⟨-, -, hn, -⟩ := hadm
    have hc : Nat.card X = ordTwistedA (n - 1) (p ^ f) := by
      by_cases hp2 : p = 2
      · subst hp2
        exact (Timmesfeld.card_statedClassicalModel_two
          (LieModel.statedClassicalModel_of_ne_zero (by omega) h)).2.1 rfl
      · exact GH74.card_of_lieModel_PSU (by omega) hp2 h
    rw [hc, ordTwistedA, Nat.sub_add_cancel (by omega : 1 ≤ n), mul_comm (n - 1) n,
      Finset.prod_congr rfl fun i _ => toNat_pow_sub_neg_one_pow (Nat.one_le_pow _ _ hp.pos) i]
    rfl
  case PSp =>
    obtain ⟨-, -, hn, -⟩ := hadm
    have hc : Nat.card X = ordBC n (p ^ f) := by
      by_cases hp2 : p = 2
      · subst hp2
        exact (Timmesfeld.card_statedClassicalModel_two
          (LieModel.statedClassicalModel_of_ne_zero (by omega) h)).2.2.1 rfl
      · exact GH74.card_of_lieModel_PSp (by omega) hp2 h
    rw [hc, ordBC, ← sq]
    rfl
  case POmegaOdd =>
    obtain ⟨-, -, hn, hp2⟩ := hadm
    have hc := (ClassicalInvolution.card_statedClassicalModel_of_ne_two hp2
      (LieModel.statedClassicalModel_of_ne_zero (by omega) h)).2.2.2.1 rfl
    have hodd : Odd (p ^ f) := (hp.eq_two_or_odd'.resolve_left hp2).pow
    rw [hc, ordBC, gcd_two_sub_one_of_odd hodd, ← sq]
    rfl
  case POmegaPlus =>
    obtain ⟨-, -, hn⟩ := hadm
    have hsc := LieModel.statedClassicalModel_of_ne_zero (by omega) h
    have hc : Nat.card X = ordD n (p ^ f) := by
      by_cases hp2 : p = 2
      · subst hp2
        exact (Timmesfeld.card_statedClassicalModel_two hsc).2.2.2.1 rfl
      · exact (ClassicalInvolution.card_statedClassicalModel_of_ne_two hp2 hsc).2.2.2.2.1 rfl
    rw [hc, ordD]
    rfl
  case POmegaMinus =>
    obtain ⟨-, -, hn⟩ := hadm
    have hsc := LieModel.statedClassicalModel_of_ne_zero (by omega) h
    have hc : Nat.card X = ordTwistedD n (p ^ f) := by
      by_cases hp2 : p = 2
      · subst hp2
        exact (Timmesfeld.card_statedClassicalModel_two hsc).2.2.2.2 rfl
      · exact (ClassicalInvolution.card_statedClassicalModel_of_ne_two hp2 hsc).2.2.2.2.2 rfl
    rw [hc, ordTwistedD]
    rfl
  case G2 =>
    rw [(Timmesfeld.card_chevalleyExceptionalModel_untwisted
      (HarrisLit.T1.F3FG.lieModel_exceptional (by decide) h)).1 rfl, ordG2]
    simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
  case F4 =>
    rw [(Timmesfeld.card_chevalleyExceptionalModel_untwisted
      (HarrisLit.T1.F3FG.lieModel_exceptional (by decide) h)).2.1 rfl, ordF4]
    simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
  case E6 =>
    rw [(Timmesfeld.card_chevalleyExceptionalModel_untwisted
      (HarrisLit.T1.F3FG.lieModel_exceptional (by decide) h)).2.2.1 rfl, ordE6]
    rfl
  case E7 =>
    rw [(Timmesfeld.card_chevalleyExceptionalModel_untwisted
      (HarrisLit.T1.F3FG.lieModel_exceptional (by decide) h)).2.2.2.1 rfl, ordE7]
    rfl
  case E8 =>
    rw [(Timmesfeld.card_chevalleyExceptionalModel_untwisted
      (HarrisLit.T1.F3FG.lieModel_exceptional (by decide) h)).2.2.2.2 rfl, ordE8]
    simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
  case twistedE6 =>
    rw [ClassicalInvolution.card_of_twistedChevalleyModel_E6 hp hf
      (HarrisLit.T1.F3FG.lieModel_exceptional (by decide) h).2, ordTwistedE6]
    rfl
  case trialityD4 =>
    have hce := HarrisLit.T1.F3FG.lieModel_exceptional (by decide) h
    have hc : Nat.card X = ordTrialityD4 (p ^ f) := by
      by_cases hp2 : p = 2
      · subst hp2
        exact Timmesfeld.card_chevalleyExceptionalModel_two hce
      · exact ClassicalInvolution.card_chevalleyExceptionalModel_of_ne_two hp2 hce
    rw [hc, ordTrialityD4]
    simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
  case twistedB2 =>
    rcases h with ⟨hcl, -⟩ | ⟨-, hce, -⟩ | ⟨-, hrt, -⟩ | ⟨-, -, hsz⟩
    · exact absurd hcl (by decide)
    · exact absurd hce (by decide)
    · exact absurd hrt (by decide)
    · obtain ⟨rfl, -, -, -, hc⟩ := GH74.card_of_suzukiModel hsz
      rw [hc, ordSuzuki]
      simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
  case twistedG2 =>
    rcases h with ⟨hcl, -⟩ | ⟨-, hce, -⟩ | ⟨-, -, hrt⟩ | ⟨-, hsz, -⟩
    · exact absurd hcl (by decide)
    · exact absurd hce (by decide)
    · obtain ⟨rfl, -, -, -, hc⟩ := ClassicalInvolution.card_of_reeTitsModel_twistedG2 hrt
      rw [hc, ordRee]
      simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
    · exact absurd hsz (by decide)
  case twistedF4 =>
    obtain ⟨-, -, -, rfl, -, -⟩ := hadm
    rcases h with ⟨hcl, -⟩ | ⟨-, hce, -⟩ | ⟨-, -, hrt⟩ | ⟨-, hsz, -⟩
    · exact absurd hcl (by decide)
    · exact absurd hce (by decide)
    · rw [card_of_reeTitsModel_twistedF4 hrt, ordTwistedF4]
      simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
    · exact absurd hsz (by decide)
  case Tits =>
    rcases h with ⟨hcl, -⟩ | ⟨-, hce, -⟩ | ⟨-, -, hrt⟩ | ⟨-, hsz, -⟩
    · exact absurd hcl (by decide)
    · exact absurd hce (by decide)
    · obtain ⟨e⟩ := Sporadic.Schreier.Tits.titsModelEquiv X p f hrt
      rw [Nat.card_congr e.toEquiv, Sporadic.Schreier.Tits.card_titsD]
      simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
    · exact absurd hsz (by decide)

theorem lieOrderFormulasInput
    : LieOrderFormulasInput := by
  intro X _ t n p f hadm h
  have hmul : Nat.card X * lieOrderDivisor t n (p ^ f) = lieOrderNumerator t n (p ^ f) := by
    rw [card_eq_lieOrder hadm h, Nat.div_mul_cancel (lieOrderDivisor_dvd_numerator hadm)]
  have hnum : lieOrderNumerator t n (p ^ f) ≠ 0 := by
    rw [lieOrderNumerator_eq hadm]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hadm.1.ne_zero))
      (lieOrderCofactor_ne_zero hadm)
  have hX : Nat.card X ≠ 0 := fun h0 => hnum (by rw [← hmul, h0, zero_mul])
  refine ⟨Nat.finite_of_card_ne_zero hX, hmul, ?_⟩
  have hfac := congrArg (fun m => m.factorization p) hmul
  rwa [Nat.factorization_mul hX (lieOrderDivisor_ne_zero hadm), add_apply,
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_lieOrderDivisor hadm), add_zero,
    factorization_lieOrderNumerator hadm] at hfac

end CFSG.ComponentClassification.CatLeafProof

end

namespace CFSG.OddStandard.Seitz77
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification.CatLeaf
open CFSG.ComponentClassification.CatLeafProof

public theorem lie_card_mul {S : Type} [Group S]
    {t : StatedLieTag} {n p f : ℕ} (h : LieModel S t n p f) :
    Nat.card S * lieOrderDivisor t n (p ^ f) = lieOrderNumerator t n (p ^ f) :=
  (lieOrderFormulasInput S t n p f (LieModel.admissible h) h).2.1

end CFSG.OddStandard.Seitz77

namespace CFSG.LocalAnalysis.GLTheoremA.I1431C2
open CFSG
open CFSG.Open
open CFSG.Blueprint
open CFSG.ComponentClassification.CatLeaf

public theorem card_eq_of_lieModel_tits {S : Type} [Group S] (hm : LieModel S .Tits 0 2 1) :
    Nat.card S = 17971200 := by
  have hadm : StatedLieAdmissible .Tits 0 2 1 := ⟨Nat.prime_two, le_rfl, rfl, rfl, rfl⟩
  obtain ⟨-, hord, -⟩ := CFSG.ComponentClassification.CatLeafProof.lieOrderFormulasInput S
    .Tits 0 2 1 hadm hm
  simpa [lieOrderDivisor, lieOrderNumerator] using hord

end CFSG.LocalAnalysis.GLTheoremA.I1431C2
