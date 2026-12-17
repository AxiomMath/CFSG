module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.FritzII.FzB0B
public import CFSG.LocalAnalysis.OddStandard.SmallF3.FritzII.FzL35d
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas

public section

namespace CFSG.OddStandard.SmallF3.FritzII

open Subgroup CFSG.OddStandard.SmallF3.HarrisU33
open scoped Pointwise

variable {G : Type} [Group G] [Finite G] {t : G} {L S : Subgroup G} {x₁ x₂ lam rho tau : G}

theorem fzbs_ker_le (h : Ctx t L S x₁ x₂ lam rho tau) {n : G} (hn : n ∈ fzN2 t x₁ x₂)
    (htn : n * t * n⁻¹ = t) (hz : ∀ z ∈ fourGrp x₁ x₂, n * z * n⁻¹ = z) :
    n ∈ ctxW t x₁ x₂ ⊔ zpowers tau := by
  have hnH : n ∈ invCent t := by
    rw [S4A.mem_invCent_iff]
    calc n * t = (n * t * n⁻¹) * n := by group
      _ = t * n := by rw [htn]
  have hAL : baseGrp x₁ x₂ ≤ L := S4A.pt_base_le_L h.toCtx0
  have hWL : ctxW t x₁ x₂ ⊓ L = baseGrp x₁ x₂ := by
    apply le_antisymm
    · intro x hx
      obtain ⟨hxW, hxL⟩ := Subgroup.mem_inf.mp hx
      obtain ⟨p, hp, a, ha, hxpa⟩ :=
        (mem_sup_iff_of_commute (S4A.pt_comm_base h.toCtx0)).mp hxW
      have haL : a ∈ L := hAL ha
      have hpL : p ∈ L := by
        have hp_eq : p = x * a⁻¹ := by rw [hxpa]; group
        rw [hp_eq]
        exact Subgroup.mul_mem L hxL (Subgroup.inv_mem L haL)
      have hpbot : p ∈ twoCore t ⊓ L := ⟨hp, hpL⟩
      rw [h.hyp.twoCore_inf, Subgroup.mem_bot] at hpbot
      rw [hxpa, hpbot, one_mul]
      exact ha
    · exact le_inf le_sup_right hAL
  have hconjL : ∀ x ∈ L, n * x * n⁻¹ ∈ L := by
    intro x hx
    have hxH : x ∈ invCent t := S4A.L_le_invCent h.hyp hx
    have hmem : (⟨n, hnH⟩ : ↥(invCent t)) * (⟨x, hxH⟩ : ↥(invCent t)) *
        (⟨n, hnH⟩ : ↥(invCent t))⁻¹ ∈ L.subgroupOf (invCent t) :=
      h.hyp.normal.conj_mem ⟨x, hxH⟩ (Subgroup.mem_subgroupOf.mpr hx) ⟨n, hnH⟩
    simpa using (Subgroup.mem_subgroupOf.mp hmem)
  have hnNormA : n ∈ Subgroup.normalizer ((baseGrp x₁ x₂ : Subgroup G) : Set G) := by
    refine mem_normalizer_of_forall_conj_mem ?_
    intro a ha
    have h1 : n * a * n⁻¹ ∈ ctxW t x₁ x₂ :=
      (Subgroup.mem_normalizer_iff.mp hn a).mp (Subgroup.mem_sup_right ha)
    have h2 : n * a * n⁻¹ ∈ L := hconjL a (hAL ha)
    rw [← hWL]
    exact Subgroup.mem_inf.mpr ⟨h1, h2⟩
  have hnormA : n ∈ invCent t ⊓
      Subgroup.normalizer ((baseGrp x₁ x₂ : Subgroup G) : Set G) :=
    Subgroup.mem_inf.mpr ⟨hnH, hnNormA⟩
  rw [h.norm_baseGrp] at hnormA
  have hset : ({rho, lam, tau} : Set G) = {tau} ∪ ({rho, lam} : Set G) := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]; tauto
  rw [hset, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure tau, ← sup_assoc] at hnormA
  have hrho_tau : rho * tau * rho⁻¹ = tau := by
    calc rho * tau * rho⁻¹ = (tau * rho) * rho⁻¹ := by rw [← h.tau_rho]
      _ = tau := by group
  have hlam_tau : lam * tau * lam⁻¹ = tau := by
    calc lam * tau * lam⁻¹ = (tau * lam) * lam⁻¹ := by rw [← h.tau_lam]
      _ = tau := by group
  have hDnorm : closure ({rho, lam} : Set G) ≤
      Subgroup.normalizer (((ctxW t x₁ x₂ ⊔ zpowers tau : Subgroup G) : Set G)) := by
    refine (Subgroup.closure_le (K := Subgroup.normalizer
      (((ctxW t x₁ x₂ ⊔ zpowers tau : Subgroup G) : Set G)))).mpr ?_
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with hg | hg
    · rw [hg]
      refine (Subgroup.mem_normalizer_iff_map_conj_eq
        (H := (ctxW t x₁ x₂ ⊔ zpowers tau : Subgroup G))).mpr ?_
      rw [Subgroup.map_sup, (Subgroup.mem_normalizer_iff_map_conj_eq.mp (fzl_rho_Z h).1),
        MonoidHom.map_zpowers]
      change ctxW t x₁ x₂ ⊔ Subgroup.zpowers (rho * tau * rho⁻¹)
        = ctxW t x₁ x₂ ⊔ Subgroup.zpowers tau
      rw [hrho_tau]
    · rw [hg]
      refine (Subgroup.mem_normalizer_iff_map_conj_eq
        (H := (ctxW t x₁ x₂ ⊔ zpowers tau : Subgroup G))).mpr ?_
      rw [Subgroup.map_sup, (Subgroup.mem_normalizer_iff_map_conj_eq.mp (fzl_lam_Z h).1),
        MonoidHom.map_zpowers]
      change ctxW t x₁ x₂ ⊔ Subgroup.zpowers (lam * tau * lam⁻¹)
        = ctxW t x₁ x₂ ⊔ Subgroup.zpowers tau
      rw [hlam_tau]
  have hnormA2 : n ∈ ((ctxW t x₁ x₂ ⊔ zpowers tau : Subgroup G) : Set G) *
      (closure ({rho, lam} : Set G) : Set G) := by
    rw [← Subgroup.coe_mul_of_right_le_normalizer_left (ctxW t x₁ x₂ ⊔ zpowers tau)
      (closure ({rho, lam} : Set G)) hDnorm]
    exact hnormA
  obtain ⟨m, hm, d, hd, hmd⟩ := hnormA2
  have hmZ : ∀ z ∈ fourGrp x₁ x₂, m * z * m⁻¹ = z := (fzbs_Wtau_act h hm).2.2.1
  have hfixd : ∀ z ∈ fourGrp x₁ x₂, d * z * d⁻¹ = z := by
    intro z hzZ
    have hd_eq : d = m⁻¹ * n := by rw [← hmd]; group
    rw [hd_eq]
    calc (m⁻¹ * n) * z * (m⁻¹ * n)⁻¹ = m⁻¹ * (n * z * n⁻¹) * m := by group
      _ = m⁻¹ * z * m := by rw [hz z hzZ]
      _ = z := by
        have h1 : m * z = z * m := by
          calc m * z = (m * z * m⁻¹) * m := by group
            _ = z * m := by rw [hmZ z hzZ]
        calc m⁻¹ * z * m = m⁻¹ * (z * m) := by group
          _ = m⁻¹ * (m * z) := by rw [← h1]
          _ = z := by group
  have hd1 : d = 1 := fzl_d_fix_eq_one h hd hfixd
  rw [← hmd, hd1]
  simpa using hm

end CFSG.OddStandard.SmallF3.FritzII
