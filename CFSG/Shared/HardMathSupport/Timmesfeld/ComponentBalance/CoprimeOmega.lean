module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection1.Defs
import CFSG.GroupTheory.FrobeniusNormalComplement
import CFSG.HardMathSupport.Timmesfeld.ComponentBalance.CoprimeOmega

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KD291N
open Subgroup

public theorem hasNormalPComplement_of_fix_omega {K : Type*} [Group K] [Finite K] {p : ℕ}
    [hp : Fact p.Prime] (hodd : p ≠ 2)
    (hfix : ∀ Q : Subgroup K, IsPGroup p Q → ∀ n ∈ normalizer (Q : Set K), ∀ x ∈ Q, x ^ p = 1 →
      n * x * n⁻¹ = x) : CFSG.HasNormalPComplement p K := by
  rw [CFSG.GroupTheory.hasNormalPComplement_iff_isPGroup_automizer]
  intro Q hQ
  apply HardMathSupport.Solomon.Coordinator.YS08.LieQ.isPGroup_of_forall_coprime
  intro a ha
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective a
  set C : Subgroup (Subgroup.normalizer (Q : Set K)) :=
    (Subgroup.centralizer (Q : Set K)).subgroupOf (Subgroup.normalizer (Q : Set K)) with hC
  have hker : (Q.normalizerMonoidHom).ker = C := Subgroup.normalizerMonoidHom_ker Q
  have : C.Normal := by rw [← hker]; infer_instance
  let ψ : (Subgroup.normalizer (Q : Set K)) ⧸ C →* MulAut Q :=
    QuotientGroup.lift C Q.normalizerMonoidHom (by rw [← hker])
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective x
    have h1 : Q.normalizerMonoidHom m = 1 := hx
    rw [QuotientGroup.eq_one_iff, ← hker]
    exact h1
  have hψn : ψ (QuotientGroup.mk n) = Q.normalizerMonoidHom n := rfl
  have hcop : (orderOf (Q.normalizerMonoidHom n)).Coprime p := by
    rw [← hψn, orderOf_injective ψ hψ]
    exact ha
  have hα : Q.normalizerMonoidHom n = 1 := by
    refine CFSG.HardMathSupport.Timmesfeld.ComponentBalance.mulAut_eq_one_of_coprime_of_fix_omega
      hodd hQ hcop ?_
    intro x hx
    apply Subtype.ext
    rw [Subgroup.normalizerMonoidHom_apply_apply_coe]
    exact hfix Q hQ n n.2 x x.2 (by rw [← Subgroup.coe_pow, hx, Subgroup.coe_one])
  rw [QuotientGroup.eq_one_iff]
  have hnC : n ∈ C := by rw [← hker]; exact hα
  exact hnC

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KD291N
