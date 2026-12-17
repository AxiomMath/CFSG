module

public import CFSG.RankThree.Classical2.OrthogonalIsotropicUnipotent
import CFSG.RankThree.Classical.SteinbergBJOrthogonalDerivedCentralizer

namespace CFSG.SeitzReduction.OmegaPilot
open Subgroup
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
open CFSG.RankThree.Classical2 (orthDerived)
set_option linter.unusedSectionVars false
variable {K : Type*} {W : Type*} [Field K] [AddCommGroup W] [Module K W] {Q : QuadraticForm K W}

public theorem eichler_mem_orthDerived_of_ne_zero_ne_one (hQ : (polarBilin Q).Nondegenerate) {c : K}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (u w : W) : eichler Q u w ∈ orthDerived Q := by
  by_cases h : Q u = 0 ∧ polar Q u w = 0
  swap
  · rw [eichler_of_not h]
    exact one_mem _
  by_cases hu0 : u = 0
  · rw [hu0, eichler_zero_left]
    exact one_mem _
  obtain ⟨y, hy⟩ : ∃ y, polar Q u y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hu0 (hQ.1 u fun v => by rw [polarBilin_apply_apply]; exact hcon v)
  obtain ⟨y', hy'⟩ : ∃ y', polar Q u y' = 1 :=
    ⟨(polar Q u y)⁻¹ • y, by rw [polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hy]⟩
  have huu : polar Q u u = 0 := polar_self_eq_zero h.1
  obtain ⟨f, hQf, hpf⟩ : ∃ f, Q f = 0 ∧ polar Q u f = 1 := by
    refine ⟨y' + (-Q y') • u, ?_, ?_⟩
    · rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, h.1, smul_zero, add_zero,
        polar_smul_right, polar_comm, hy', smul_eq_mul, mul_one, add_neg_cancel]
    · rw [polar_add_right, polar_smul_right, huu, smul_zero, add_zero, hy']
  let P : HypPair Q := ⟨u, f, h.1, hQf, hpf⟩
  have hw₀ : P.proj w ∈ P.perp := P.proj_mem_perp w
  have hwu : polar Q w u = 0 := by rw [polar_comm]; exact h.2
  have hw : w = P.proj w + polar Q w f • u := by
    change w = (w - polar Q w f • u - polar Q w u • f) + polar Q w f • u
    rw [hwu, zero_smul, sub_zero, sub_add_cancel]
  have hE : eichler Q u w = eichler Q P.e (P.proj w) := by
    change eichler Q u w = eichler Q u (P.proj w)
    conv_lhs => rw [hw]
    exact eichler_add_smul_self h.1 _ _
  rw [hE]
  exact CFSG.RankThree.Classical.eichler_mem_commutator_orthogonalGroup hc0 hc1 P hw₀

end CFSG.SeitzReduction.OmegaPilot
