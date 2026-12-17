module

public import CFSG.Open.StatedDefs
import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.FactorSL
import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.FactorSU
import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieCompAlgCore
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

namespace CFSG.LocalAnalysis.GLTheoremA.I2017Cls
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.HardMathSupport.Solomon.Coordinator.LieComp

public theorem sl_not_alt_eight {E : Type} [Field E] [Fintype E] {m e : ℕ} (hm : 2 ≤ m)
    (he : 2 ≤ e) (hE : Fintype.card E = 2 ^ e) {X : Type} [Group X]
    (g : Matrix.SpecialLinearGroup (Fin m) E →* X) (hg : Function.Surjective g)
    (hker : g.ker ≤ Subgroup.center (Matrix.SpecialLinearGroup (Fin m) E))
    (eX : X ⧸ Subgroup.center X ≃* ↥(alternatingGroup (Fin 8))) : False := by
  classical
  have h4 : 4 ≤ Fintype.card E := by
    rw [hE]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hperf := (slFactorFacts_holds E m hm (fun _ => h4)).perfect
  have : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin m) E) := Group.isPerfect_def.mpr hperf
  have hE' : Nat.card E = 2 ^ e := by rw [Nat.card_eq_fintype_card, hE]
  have hcardQ : Nat.card (X ⧸ Subgroup.center X) = 20160 := by
    rw [Nat.card_congr eX.toEquiv, card_alt8]
  have h2 := KD264Lie.pow_dvd_card_centerQuotient_of_surjective_specialLinear (by omega)
    (by omega) hE' g hg hker hperf
  rw [hcardQ] at h2
  have hb := two_pow_dvd_20160 h2
  have hm3 : m ≤ 3 := by
    by_contra hc
    have h12 : 4 * 3 ≤ m * (m - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h6 : 6 ≤ m * (m - 1) / 2 := by omega
    have h12' : 2 * 6 ≤ e * (m * (m - 1) / 2) := Nat.mul_le_mul he h6
    omega
  rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
  ·
    norm_num at hb
    have hsplit :=
      KD264Lie.card_eq_card_centerQuotient_mul_card_center_of_surjective hperf g hg hker
    rw [hcardQ, LinearFlag.card_SL_eq (K := E) (n := 2) (by norm_num), hE'] at hsplit
    have hz : Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) E)) ≤ 2 := by
      rw [Nat.card_congr
        (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin 2)).toEquiv]
      exact (card_rootsOfUnity (k := Fintype.card (Fin 2)) (R := E)).trans_eq
        (Fintype.card_fin 2)
    generalize Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) E)) = z at hsplit hz
    interval_cases e <;> norm_num [Finset.Icc_self] at hsplit <;> omega
  ·
    have he2 : e = 2 := by
      norm_num at hb
      omega
    subst he2
    exact CFSG.HardMathSupport.Solomon.Coordinator.false_of_projectiveSL_alt_eight (F := E)
      (by rw [hE']; norm_num)
      (((QuotientGroup.quotientMulEquivOfEq (LinearFlag.scalars_eq_center 3 E)).trans
        (CFSG.ComponentClassification.PerfectCentralQuotient.equivalence g hg hker)).trans eX)

end CFSG.LocalAnalysis.GLTheoremA.I2017Cls

namespace CFSG.LocalAnalysis.GLTheoremA.I2017Cls
open CFSG.Open
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.HardMathSupport.Solomon.Coordinator.LieComp

public theorem su_not_alt_eight {E : Type} [Field E] [Fintype E] {m Q f : ℕ}
    (hQ : Q = 2 ^ f) (hm : 3 ≤ m) (hf : 1 ≤ f) (hne : (m, Q) ≠ (3, 2))
    (hE : Fintype.card E = Q ^ 2) {X : Type} [Group X] (g : ↥(StatedSU m Q E) →* X)
    (hg : Function.Surjective g) (hker : g.ker ≤ Subgroup.center ↥(StatedSU m Q E))
    (eX : X ⧸ Subgroup.center X ≃* ↥(alternatingGroup (Fin 8))) : False := by
  classical
  subst hQ
  have hperf := (suFactorFacts_holds E m (2 ^ f) hE hm hne).perfect
  have hE' : Nat.card E = (2 ^ f) ^ 2 := by rw [Nat.card_eq_fintype_card, hE]
  have hcardQ : Nat.card (X ⧸ Subgroup.center X) = 20160 := by
    rw [Nat.card_congr eX.toEquiv, card_alt8]
  have h2 := two_pow_dvd_card_centerQuotient_su hm hf hne hE' g hg hker hperf
  rw [hcardQ] at h2
  have hb := two_pow_dvd_20160 h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP E 2 := CFSG.ClassicalGroups.Unitary.charP_of_card_sq (p := 2) (f := f) hE'
  have hUF : UnitaryFieldData 2 f E := SeitzReduction.SymplecticPilot.ctua_unitaryFieldData hE' hf
  have hsplit := KD264Lie.card_eq_card_centerQuotient_mul_card_center_of_surjective hperf g hg hker
  rw [hcardQ] at hsplit
  generalize Nat.card (Subgroup.center ↥(StatedSU m (2 ^ f) E)) = z at hsplit
  have hm4 : m ≤ 4 := by
    by_contra hc
    have h20 : 5 * 4 ≤ m * (m - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h10 : 10 ≤ m * (m - 1) / 2 := by omega
    have h10' : 1 * 10 ≤ f * (m * (m - 1) / 2) := Nat.mul_le_mul hf h10
    omega
  rcases (show m = 3 ∨ m = 4 by omega) with rfl | rfl
  ·
    have hf2 : f = 2 := by
      have hf1 : f ≠ 1 := by
        rintro rfl
        exact hne rfl
      norm_num at hb
      omega
    subst hf2
    have hval : Nat.card ↥(StatedSU 3 (2 ^ 2) E) = 62400 := by
      rw [KD264Lie.card_statedSU_eq_nat hUF (by norm_num)]
      decide
    rw [hval] at hsplit
    omega
  ·
    have hf1 : f = 1 := by
      norm_num at hb
      omega
    subst hf1
    have hval : Nat.card ↥(StatedSU 4 (2 ^ 1) E) = 25920 := by
      rw [KD264Lie.card_statedSU_eq_nat hUF (by norm_num)]
      decide
    rw [hval] at hsplit
    omega

end CFSG.LocalAnalysis.GLTheoremA.I2017Cls
