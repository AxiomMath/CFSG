module

public import CFSG.HardMathSupport.MathTwE6.MonsterThreeBIrr
public import CFSG.HardMathSupport.MathTwE6.ExtraspecialComponentsApply
public import Certificates.Certificate136207
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
public import Certificates.Kernel.M3BSyl.Sylow
import CFSG.Shared.Certificates.Kernel.M3BIrr
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Finite

public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.HardMathSupport.MathTwE6.M3BIrr

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated CFSG.Monster.B.Pinned
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF (QQ tbL tbL_conj QQ_le_tbL tbb₁_mem
  tbb₂_mem card_QQ not_three_pow_21_dvd factorization_tbL le_zpowers_of_le_CQ isAct_b₁ isAct_b₂)


theorem tbL_le_normalizer_zpowers :
    tbL ≤ Subgroup.normalizer ((Subgroup.zpowers tbw : Subgroup Gmat) : Set Gmat) := by
  have : Finite Gmat := CFSG.Monster.Generated.instFiniteSubtypeLinearEquivRatIdSpaceBMemSubgroupGmat
  intro b hb
  refine StandardType.mem_normalizer_of_forall_conj_mem ?_
  refine conj_mem_of_mem_closure (S := {tbb₁, tbb₂} ∪ Set.range tbq) ?_ hb
  rintro b' ((rfl | rfl) | ⟨j, rfl⟩)
  · refine conj_mem_zpowers ?_
    have h2 : tbb₁⁻¹ * tbw * tbb₁ = tbw ^ 2 := isAct_b₁.2
    rw [h2]
    exact pow_mem (Subgroup.mem_zpowers _) _
  · refine conj_mem_zpowers ?_
    have h2 : tbb₂⁻¹ * tbw * tbb₂ = tbw ^ 1 := isAct_b₂.2
    rw [h2]
    exact pow_mem (Subgroup.mem_zpowers _) _
  · refine conj_mem_zpowers ?_
    have hc := tbCommData.commute_of_mem (Subgroup.subset_closure ⟨j, rfl⟩)
      (Subgroup.mem_zpowers tbw)
    rw [mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]
    exact Subgroup.mem_zpowers _

theorem components_dvd_card_mulAut (hirr : irrCheck () = true)
    (hsyl : CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.SylFact) :
    ∀ J : Subgroup Gmat,
      CFSG.Open.IsComponentOf J
        (Subgroup.centralizer ((Subgroup.zpowers tbw : Subgroup Gmat) : Set Gmat)) →
      9 ∣ (Subgroup.center J).index → 3 ^ 12 ∣ Nat.card (MulAut J) := by
  have : Finite Gmat := CFSG.Monster.Generated.instFiniteSubtypeLinearEquivRatIdSpaceBMemSubgroupGmat
  have hcardG : Nat.card Gmat = CFSG.Open.monsterOrder := CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder
  have hLQ : tbL ≤ Subgroup.normalizer (QQ : Set Gmat) := fun b hb =>
    StandardType.mem_normalizer_of_forall_conj_mem (tbL_conj b hb)
  have hLX : tbL ≤ Subgroup.normalizer
      (Subgroup.centralizer ((Subgroup.zpowers tbw : Subgroup Gmat) : Set Gmat) : Set Gmat) :=
    fun b hb => mem_normalizer_centralizer_of_mem
      (tbL_le_normalizer_zpowers hb)
  have hL3 : (Nat.card Gmat).factorization 3 ≤ (Nat.card tbL).factorization 3 := by
    rw [factorization_tbL hsyl]
    by_contra h
    exact not_three_pow_21_dvd (hcardG ▸ (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three
      Nat.card_pos.ne').2 (by omega))
  have hCQ := CFSG.HardMathSupport.MathTwE6.card_le_three_of_le_centralizer tbw tbw_pow_three QQ
    tbL hLQ hL3 (le_zpowers_of_le_CQ hsyl)
  have hrel : (Subgroup.zpowers tbw).relIndex QQ = 3 ^ 12 := by
    have h := Subgroup.relIndex_mul_card (H := Subgroup.zpowers tbw) (K := QQ)
    rw [inf_of_le_left (Subgroup.zpowers_le.2 tbCommData.mem_z), Nat.card_zpowers,
      tbCommData.orderOf_z, card_QQ] at h
    omega
  have hidx : ¬ (Subgroup.zpowers tbw).relIndex QQ ∣ (10 : ℕ).factorial := by
    rw [hrel]; decide
  have hG : ¬ 9 ^ (10 + 1) ∣ Nat.card Gmat := fun h =>
    not_three_pow_21_dvd (hcardG ▸ (pow_dvd_pow 3 (by norm_num : 21 ≤ 22)).trans
      (by simpa [show (9 : ℕ) ^ 11 = 3 ^ 22 by norm_num] using h))
  intro J hJ hJ9
  have := CFSG.HardMathSupport.MathTwE6.component_relIndex_dvd_card_mulAut tbw _ QQ tbL 10
    QQ_le_tbL hLQ hLX hCQ (fun N hN hnorm => tbL_dichotomy hirr N hN hnorm) hidx hG J hJ hJ9
  rwa [hrel] at this

theorem components_dvd_card_mulAut_of_certificates :
    ∀ J : Subgroup Gmat,
      CFSG.Open.IsComponentOf J
        (Subgroup.centralizer ((Subgroup.zpowers tbw : Subgroup Gmat) : Set Gmat)) →
      9 ∣ (Subgroup.center J).index → 3 ^ 12 ∣ Nat.card (MulAut J) :=
  components_dvd_card_mulAut CertificateChecks.KernelM3BIrr.irrCheck_true
    CFSG.KC.M3BS.m3bs_sylFact

end CFSG.HardMathSupport.MathTwE6.M3BIrr
