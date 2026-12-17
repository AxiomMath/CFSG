module

public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieInnGoodTwE6Three
public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieInnGoodTwE6Out
public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieInnGoodTwE6Four
public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieInnGoodTwE6Cyc3
public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieInnGoodTwE6Cyc6
public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieInnGoodTwE6Lang
public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieInnGoodTwE6LangTorus
import CFSG.HardMathSupport.Timmesfeld.LocalTwo.ExcInnerFamTw
import CFSG.LieType.SeitzGeneration.ExcHigh.Classes
public import CFSG.HardMathSupport.Timmesfeld.LocalTwo.ExcInnerTorus
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.Data.Nat.Prime.Defs

public section

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie

open CFSG.Open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.SeitzGeneration CFSG.ComponentClassification.OuterAutomorphisms
  CFSG.HardMathSupport.Solomon.Coordinator

set_option linter.unusedSectionVars false


theorem perfectCentralizerPlanes_cat_twistedE6 (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.twistedE6 q).Valid) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpq : p ≠ q.p) : PerfectCentralizerPlanes p (Cat ⟨.twistedE6 q, hv⟩) := by
  classical
  obtain ⟨K, hF, σ, hK, hσ, ⟨e⟩⟩ := exists_catEquiv_twistedE6 q hv
  let : Field K := hF
  have hℓ := q.prime_p
  have hf := q.exponent_pos
  have hqc : q.card = q.p ^ q.exponent := TauCeti.PrimePower.card_def q
  have : Finite K := Nat.finite_of_card_ne_zero (by
    rw [hK]
    exact pow_ne_zero _ (pow_ne_zero _ hℓ.ne_zero))
  have : Fact p.Prime := ⟨hp⟩
  have hpK : ¬ p ∣ q.p ^ q.exponent := fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hℓ).1 (hp.dvd_of_dvd_pow h))
  have hp3 : 3 < p := by omega
  have hn1 : 1 ≤ q.p ^ q.exponent := Nat.one_le_pow _ _ hℓ.pos
  have hplanes : PerfectCentralizerPlanes p (twistedE6RootGroup K σ) := by
    by_cases hcnt : 2 ≤ degCountTw (orderOf (((q.p ^ q.exponent : ℕ)) : ZMod p))
    · rcases T263.DX.degCountTw_mem hcnt with h1 | h2 | h3 | h4 | h6
      ·
        by_cases hp7 : 7 ≤ p
        · exact PerfectCentralizerPlanes.of_mulEquiv e
            (perfectCentralizerPlanes_cat_twistedE6_one q hv hp hp7 hpq (by rw [hqc]; exact h1))
        · have hp5' : p = 5 := by
            have : p = 5 ∨ p = 6 := by omega
            rcases this with h | h
            · exact h
            · subst h
              exact absurd hp (by norm_num)
          subst hp5'
          have hd : 5 ∣ q.p ^ q.exponent - 1 :=
            dvd_sub_one_of_orderOf_eq_one' hn1 h1
          exact perfectCentralizerPlanes_twistedE6_five hℓ hf hK σ hσ hpK (Or.inl (by omega))
      ·
        by_cases hp7 : 7 ≤ p
        · exact PerfectCentralizerPlanes.of_mulEquiv e
            (perfectCentralizerPlanes_cat_twistedE6_two q hv hp hp7 hpq (by rw [hqc]; exact h2))
        · have hp5' : p = 5 := by
            have : p = 5 ∨ p = 6 := by omega
            rcases this with h | h
            · exact h
            · subst h
              exact absurd hp (by norm_num)
          subst hp5'
          have hd : 5 ∣ q.p ^ q.exponent + 1 :=
            dvd_add_one_of_orderOf_eq_two hp h2
          exact perfectCentralizerPlanes_twistedE6_five hℓ hf hK σ hσ hpK (Or.inr (by omega))
      ·
        have hd : p ∣ (q.p ^ q.exponent) ^ 2 + q.p ^ q.exponent + 1 :=
          dvd_sq_add_add_one_of_orderOf hp h3
        exact perfectCentralizerPlanes_twistedE6_three_cyc hℓ K hf hK σ hσ hp hp3 hd
      ·
        have hd : p ∣ (q.p ^ q.exponent) ^ 2 + 1 := dvd_sq_add_one_of_orderOf hp h4
        have : Fact q.p.Prime := ⟨hℓ⟩
        have : Fintype K := Fintype.ofFinite K
        have : CharP K q.p := charP_of_card_eq_prime_pow (f := q.exponent * 2)
          (by rw [← Nat.card_eq_fintype_card, hK, ← pow_mul])
        exact perfectCentralizerPlanes_twistedE6_four K hf hK σ hσ hp hp5 hd
      ·
        have hq0 : (((q.p ^ q.exponent : ℕ)) : ZMod p) ≠ 0 := fun h =>
          hpK ((ZMod.natCast_eq_zero_iff _ p).1 h)
        have hdvd : 6 ∣ p - 1 := h6 ▸ ZMod.orderOf_dvd_card_sub_one hq0
        have hpne5 : p ≠ 5 := by
          rintro rfl
          norm_num at hdvd
        have hp7 : 7 ≤ p :=
          seven_le_of_prime_of_five_lt hp (by omega)
        have hq3 : 3 ≤ q.p ^ q.exponent := by
          have h2 : 2 ≤ q.p ^ q.exponent := Nat.one_lt_pow hf.ne' hℓ.one_lt
          by_contra hlt
          have hq2 : q.p ^ q.exponent = 2 := by omega
          rw [hq2] at h6
          exact HardMathSupport.Timmesfeld.LangTorus.orderOf_two_ne hp hp7
            (Or.inr (Or.inr (Or.inr rfl))) h6
        exact perfectCentralizerPlanes_twistedE6_six hℓ hf K hK σ hσ hp hp7 hpK h6 hq3
    · exact PerfectCentralizerPlanes.of_rankLE1 hp
        (rankLE1_twistedE6 hℓ hf K hK σ hσ hp hpK (by omega))
  exact PerfectCentralizerPlanes.of_mulEquiv e.symm hplanes

theorem innGoodAt_twistedE6 (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.twistedE6 q).Valid) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpq : p ≠ q.p) (h32 : ¬ (p = 3 ∧ q.card = 2)) :
    InnGoodAt p (.twistedE6 q) (Cat ⟨.twistedE6 q, hv⟩) := by
  classical
  obtain ⟨K, hF, σ, hK, hσ, ⟨e⟩⟩ := exists_catEquiv_twistedE6 q hv
  let : Field K := hF
  have hℓ := q.prime_p
  have hf := q.exponent_pos
  have hqc : q.card = q.p ^ q.exponent := TauCeti.PrimePower.card_def q
  have : Finite K := Nat.finite_of_card_ne_zero (by
    rw [hK]
    exact pow_ne_zero _ (pow_ne_zero _ hℓ.ne_zero))
  refine innGoodAt_of_mulEquiv e.symm ?_
  intro D hD hcard hle
  left
  rcases eq_or_ne p 3 with rfl | hp3
  · exact exists_good_twistedE6_three hℓ (Ne.symm hpq) hf (fun h => h32 ⟨rfl, by rw [hqc]; exact h⟩)
      hK σ hσ D (fun α hα => mem_inndiag_of_mem_innAutDerived_twistedE6 hℓ hf hK σ hσ (hle hα))
      hD hcard
  · have hp5 : 5 ≤ p := hp.five_le_of_ne_two_of_ne_three hp2 hp3
    have hplanes : PerfectCentralizerPlanes p (twistedE6RootGroup K σ) :=
      PerfectCentralizerPlanes.of_mulEquiv e (perfectCentralizerPlanes_cat_twistedE6 q hv hp hp5 hpq)
    have hZ : Subgroup.center (twistedE6RootGroup K σ) = ⊥ :=
      exceptional_fixed_center_trivial TwistTag.E6 K σ
    have hDi : D ≤ inner (twistedE6RootGroup K σ) := fun α hα =>
      mem_inner_of_mem_innAutDerived_of_pow_eq_one_twistedE6 hℓ hf hK σ hσ hp hp3 (hle hα)
        (hD.2 α hα)
    exact exists_good_of_le_inner hZ hplanes hD hcard hDi

theorem lieInnGood_twistedE6 : LieInnGood fun d => ∃ q, d = .twistedE6 q := by
  intro d p hp hp2 hpc h3 h5 hP
  obtain ⟨idx, hv⟩ := d
  obtain ⟨q, rfl⟩ := hP
  refine innGoodAt_twistedE6 q hv hp hp2 ?_ h3
  rwa [TauCeti.LieTypeIndex.characteristic_twistedE6 q] at hpc

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie

end
