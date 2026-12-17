module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10KS3
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10TwoCore
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10K0Aux
public import CFSG.CharacterTheory.BrauerThirdMainTheorem.CentralResidueMaps
public import CFSG.CharacterTheory.BrauerThirdMainTheorem.NormalizerClassLifting
public import CFSG.CharacterTheory.BrauerThirdMainTheorem.PrincipalClassDefects
public import CFSG.CharacterTheory.Semidihedral.Principal.DegreeZeroGram
public import CFSG.CharacterTheory.TwoRankLowerBound.BrauerCharacterCriterion
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10Inputs
public import CFSG.LocalAnalysis.RankThreeEvenClassification.ComponentCore
public import CFSG.Walter.JRAssembly
import CFSG.Shared.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10KS1

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

theorem sec10L104_cent_Q [Finite G] (hP5 : Asc82FactPockets5) (hC5 : Asc82FactCentZ5)
    {t : G} {L S : Subgroup G} {z : G} {K1 K2 : Subgroup G} (hpsp : IsPSp43 L)
    (hctx : Sec10Ctx G t L S z K1 K2) :
    ∀ k ∈ K1 ⊔ K2, (∀ q ∈ secQ K1 K2, k * q = q * k) → k ∈ zpowers z := by
  intro k hk hkc
  have hsup := sec10KS_twoCore_sup hP5 hC5 hpsp hctx
  have hc12 : ∀ a ∈ K1, ∀ b ∈ K2, a * b = b * a := sec10Z_comm hP5 hpsp hctx
  obtain ⟨a, ha, b, hb, hkab⟩ := LocalAnalysis.RankThreeTheoremC.u3l42_decomp hc12 hk
  have haZ : a ∈ zpowers z := by
    refine sec10KS_cent_Qi hP5 hC5 hpsp hctx a ha (fun q hq => ?_)
    have hqQ : q ∈ secQ K1 K2 := by rw [hsup]; exact Subgroup.mem_sup_left hq
    have h1 := hkc q hqQ
    have hbq : b * q = q * b := (hc12 q (twoCoreIn_le K1 hq) b hb).symm
    rw [hkab] at h1
    calc a * q = a * q * b * b⁻¹ := by group
      _ = a * (q * b) * b⁻¹ := by rw [mul_assoc a q b]
      _ = a * (b * q) * b⁻¹ := by rw [hbq]
      _ = (a * b) * q * b⁻¹ := by group
      _ = q * (a * b) * b⁻¹ := by rw [h1]
      _ = q * a := by group
  have hbZ : b ∈ zpowers z := by
    refine sec10KS_cent_Qi hP5 hC5 hpsp hctx.swap b hb (fun q hq => ?_)
    have hqQ : q ∈ secQ K1 K2 := by rw [hsup]; exact Subgroup.mem_sup_right hq
    have h1 := hkc q hqQ
    have haq : a * q = q * a := hc12 a ha q (twoCoreIn_le K2 hq)
    rw [hkab] at h1
    calc b * q = a⁻¹ * (a * b * q) := by group
      _ = a⁻¹ * (q * (a * b)) := by rw [h1]
      _ = a⁻¹ * (q * a) * b := by group
      _ = a⁻¹ * (a * q) * b := by rw [haq]
      _ = q * b := by group
  rw [hkab]
  exact Subgroup.mul_mem _ haZ hbZ

theorem sec10L104_conj_Q {K1 K2 : Subgroup G} :
    ∀ k ∈ K1 ⊔ K2, ∀ q ∈ secQ K1 K2, k * q * k⁻¹ ∈ secQ K1 K2 := by
  intro k hk q hq
  have h := (Subgroup.normal_subgroupOf_iff (twoCoreIn_le (K1 ⊔ K2))).mp
    (twoCoreIn_normal_in (K1 ⊔ K2))
  exact h q k hq hk

end CFSG.OddStandard.SmallF3.Omega
