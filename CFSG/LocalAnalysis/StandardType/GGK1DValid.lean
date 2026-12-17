module

public import CFSG.LocalAnalysis.StandardType.GGK1DDefs
public import CFSG.LocalAnalysis.StandardType.GGK1DWitt

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly CFSG.Open Polynomial
open CFSG.RankThree.PartOne.KCPrimary
open CFSG.RankThree.PartOne.KCOrthogonal (OddOrderIsometry reciprocalPolynomial fixedSpace)
open CFSG.RankThree.Classical (IsReciprocalTransversal)
open CFSG.GroupTheory.WeirSylow
section ggK1DvLift

open Matrix

end ggK1DvLift


private theorem ggK1Dv_eps0_of_head_zero {p nf r : ℕ} {K : Type} [Field K] [Finite K]
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ 2 ^ nf - 1 ∨ p ∣ 2 ^ nf + 1)
    (hnf : 1 ≤ nf) (hK : Nat.card K = 2 ^ nf)
    {x : ↥(LargeEvenOmega (LargeEvenQPlus K r))} {m : List ℕ}
    (hm : GGK1DMultOf p nf (ggMultOrd p nf) r K (x : GL (Fin r ⊕ Fin r) K) m)
    (hx : x ^ p = 1) :
    m.headD 0 = 0 → ggMultEps0 p (ggMultOrd p nf) false m = true := by
  intro h0
  have : CharP K 2 := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
  have hxO := ggK1Dw_omegaLift_plus (K := K) hp hp2 hnf hK hx
  obtain ⟨s, hs⟩ := hxO.even_finrank_fixed
  have hdim : Module.finrank K
      (primaryComponent (ggK1DOrthEnd (x : GL (Fin r ⊕ Fin r) K)) (X - 1)) = 2 * s := by
    rw [ggK1Dw_primaryComponent_eq_fixedSpace]
    omega
  have hfin0 : Module.finrank K
      (primaryComponent (ggK1DOrthEnd (x : GL (Fin r ⊕ Fin r) K)) (X - 1)) = 0 := by
    have hhead := hm.head_eq
    omega
  have hbot : primaryComponent (ggK1DOrthEnd (x : GL (Fin r ⊕ Fin r) K)) (X - 1) = ⊥ :=
    Submodule.finrank_eq_zero.mp hfin0
  have : Subsingleton ↥(primaryComponent
      (ggK1DOrthEnd (x : GL (Fin r ⊕ Fin r) K)) (X - 1)) := by rw [hbot]; infer_instance
  have hP : IsPlusType
      ((TableBOrth.qPlusForm K r).restrict
        (primaryComponent (ggK1DOrthEnd (x : GL (Fin r ⊕ Fin r) K)) (X - 1))) :=
    isPlusType_of_subsingleton _
  have hw := ggK1D_v0_witt_plus (K := K) hp hp2 hdvd hnf hK hm hx
    (TableBOrth.qPlusForm K r) (TableBOrth.coe_qPlusForm (K := K) r).symm
  exact hw.mp hP

private theorem ggK1Dv_eps0_of_head_zero_minus {p nf r : ℕ} {K : Type} [Field K] [Finite K]
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ 2 ^ nf - 1 ∨ p ∣ 2 ^ nf + 1)
    (hnf : 1 ≤ nf) (hK : Nat.card K = 2 ^ nf) {b c : K}
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    {x : ↥(LargeEvenOmega (LargeEvenQMinus (r - 1) b c))} {m : List ℕ}
    (hm : GGK1DMultOf p nf (ggMultOrd p nf) r K
      (x : GL (LargeEvenMinusIdx (r - 1)) K) m)
    (hx : x ^ p = 1) :
    m.headD 0 = 0 → ggMultEps0 p (ggMultOrd p nf) true m = true := by
  intro h0
  have : CharP K 2 := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
  have hxO := ggK1Dw_omegaLift_minus (K := K) hp hp2 hnf hK hirr hx
  obtain ⟨s, hs⟩ := hxO.even_finrank_fixed
  have hdim : Module.finrank K
      (primaryComponent (ggK1DOrthEnd (x : GL (LargeEvenMinusIdx (r - 1)) K)) (X - 1)) =
        2 * s := by
    rw [ggK1Dw_primaryComponent_eq_fixedSpace]
    omega
  have hfin0 : Module.finrank K
      (primaryComponent (ggK1DOrthEnd (x : GL (LargeEvenMinusIdx (r - 1)) K)) (X - 1)) = 0 := by
    have hhead := hm.head_eq
    omega
  have hbot : primaryComponent
      (ggK1DOrthEnd (x : GL (LargeEvenMinusIdx (r - 1)) K)) (X - 1) = ⊥ :=
    Submodule.finrank_eq_zero.mp hfin0
  have : Subsingleton ↥(primaryComponent
      (ggK1DOrthEnd (x : GL (LargeEvenMinusIdx (r - 1)) K)) (X - 1)) := by
    rw [hbot]; infer_instance
  have hP : IsPlusType
      ((TableBOrth.qMinusForm K (r - 1) b c).restrict
        (primaryComponent (ggK1DOrthEnd (x : GL (LargeEvenMinusIdx (r - 1)) K)) (X - 1))) :=
    isPlusType_of_subsingleton _
  have hw := ggK1D_v0_witt_minus (K := K) hp hp2 hdvd hnf hK hirr hm hx
    (TableBOrth.qMinusForm K (r - 1) b c)
    (TableBOrth.coe_qMinusForm (K := K) (r - 1) b c).symm
  exact hw.mp hP

theorem ggK1D_core_valid_plus {p nf r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ 2 ^ nf - 1 ∨ p ∣ 2 ^ nf + 1) (h4 : 4 ≤ r) {K : Type} [Field K]
    (hnf : 1 ≤ nf) (hK : Nat.card K = 2 ^ nf)
    {x : ↥(LargeEvenOmega (LargeEvenQPlus K r))} {m : List ℕ}
    (hm : GGK1DMultOf p nf (ggMultOrd p nf) r K (x : GL (Fin r ⊕ Fin r) K) m)
    (hx : x ^ p = 1) :
    GGMultValidCl ⟨.D, r, nf⟩ p (ggMultDatumD p nf (ggMultOrd p nf) false m) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; positivity)
  have hd0 : ggMultOrd p nf ≠ 0 := by
    rcases hdvd with h | h
    · rw [ggMultOrd, ite_eq_left h]; exact one_ne_zero
    · by_cases h1 : p ∣ 2 ^ nf - 1
      · rw [ggMultOrd, ite_eq_left h1]; exact one_ne_zero
      · rw [ggMultOrd, ite_eq_right h1, ite_eq_left h]; exact two_ne_zero
  refine ⟨.D r, false, nf, by simp [ggKacTypeClOfLabel, h4], ?_⟩
  exact (mem_ggMultTableCl_D hd0).mpr
    ⟨m, hm.length_eq, hm.sum_eq, ggK1Dv_eps0_of_head_zero hp hp2 hdvd hnf hK hm hx, rfl⟩

theorem ggK1D_core_valid_minus {p nf r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ 2 ^ nf - 1 ∨ p ∣ 2 ^ nf + 1) (h4 : 4 ≤ r) {K : Type} [Field K]
    (hnf : 1 ≤ nf) (hK : Nat.card K = 2 ^ nf) {b c : K}
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    {x : ↥(LargeEvenOmega (LargeEvenQMinus (r - 1) b c))} {m : List ℕ}
    (hm : GGK1DMultOf p nf (ggMultOrd p nf) r K
      (x : GL (LargeEvenMinusIdx (r - 1)) K) m) (hx : x ^ p = 1) :
    GGMultValidCl ⟨.twD, r, nf⟩ p (ggMultDatumD p nf (ggMultOrd p nf) true m) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; positivity)
  have hd0 : ggMultOrd p nf ≠ 0 := by
    rcases hdvd with h | h
    · rw [ggMultOrd, ite_eq_left h]; exact one_ne_zero
    · by_cases h1 : p ∣ 2 ^ nf - 1
      · rw [ggMultOrd, ite_eq_left h1]; exact one_ne_zero
      · rw [ggMultOrd, ite_eq_right h1, ite_eq_left h]; exact two_ne_zero
  refine ⟨.D r, true, nf, by simp [ggKacTypeClOfLabel, h4], ?_⟩
  exact (mem_ggMultTableCl_D hd0).mpr
    ⟨m, hm.length_eq, hm.sum_eq,
      ggK1Dv_eps0_of_head_zero_minus hp hp2 hdvd hnf hK hirr hm hx, rfl⟩

end CFSG.StandardType

end
