module

public import CFSG.Sporadic.Schreier.LyR3EFusion

public section

namespace CFSG.AGLEmbedding.R3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier
open Certificates.certificate3085 (lySeed)

theorem eq_top_of_conj_invol
    {L : Subgroup (J lySeed)} (hCL : lyC lySeed ≤ L) {l t : J lySeed} (hl : l ∈ L) (htC : t ∈ lyC lySeed)
    (ht2 : orderOf t = 2) (htz : t ≠ lyz lySeed) (hlt : l * lyz lySeed * l⁻¹ = t) : L = ⊤ := by
  have hSC : (lySylow : Subgroup (J lySeed)) ≤ lyC lySeed := lyS_le_lyC
  obtain ⟨c₁, hc₁, hc₁t⟩ : ∃ c ∈ lyC lySeed, c * t * c⁻¹ ∈ lyS lySeed := by
    have hp : IsPGroup 2 (Subgroup.zpowers (⟨t, htC⟩ : ↥(lyC lySeed))) := by
      apply IsPGroup.of_card (n := 1)
      rw [Nat.card_zpowers, pow_one, Subgroup.orderOf_mk]
      exact ht2
    obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq ↥(lyC lySeed) Q (lySylow.subtype hSC)
    have hmem := Subgroup.smul_mem_pointwise_smul (⟨t, htC⟩ : ↥(lyC lySeed)) (MulAut.conj g)
      (Q : Subgroup ↥(lyC lySeed)) (hQ (Subgroup.mem_zpowers _))
    rw [← Sylow.coe_subgroup_smul, hg, Sylow.coe_subtype, Subgroup.mem_subgroupOf] at hmem
    refine ⟨g, g.2, ?_⟩
    simpa [MulAut.smul_def, lySylow_coe] using hmem
  have hs2 : orderOf (c₁ * t * c₁⁻¹) = 2 := by
    have := MulEquiv.orderOf_eq (MulAut.conj c₁) t
    rw [MulAut.conj_apply] at this
    rw [this, ht2]
  have hnc : ¬∀ x ∈ lyS lySeed, x * (c₁ * t * c₁⁻¹) = (c₁ * t * c₁⁻¹) * x := by
    intro hc
    have hcen : (⟨c₁ * t * c₁⁻¹, hc₁t⟩ : lyS lySeed) ∈ Subgroup.center (lyS lySeed) := by
      rw [Subgroup.mem_center_iff]
      intro g
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      exact hc g.1 g.2
    rw [center_lyS, mem_zpowers_zS] at hcen
    rcases hcen with h | h
    · have h0 := congrArg Subtype.val h
      rw [Subgroup.coe_one] at h0
      have h1 : c₁ * t * c₁⁻¹ = 1 := h0
      rw [h1, orderOf_one] at hs2
      exact absurd hs2 (by norm_num)
    · have h0 := congrArg Subtype.val h
      have h1 : c₁ * t * c₁⁻¹ = lyz lySeed := h0
      have hcz : c₁ * lyz lySeed = lyz lySeed * c₁ := by
        rw [lyC_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hc₁
        exact hc₁
      apply htz
      calc t = c₁⁻¹ * (c₁ * t * c₁⁻¹) * c₁ := by group
        _ = c₁⁻¹ * lyz lySeed * c₁ := by rw [h1]
        _ = lyz lySeed := by rw [mul_assoc, ← hcz, ← mul_assoc, inv_mul_cancel, one_mul]
  obtain ⟨c₂, hc₂, hc₂f⟩ := conj_to_f hc₁t hs2 hnc
  refine (eq_top_of_conj_lyf hCL ⟨c₂⁻¹ * c₁ * l, L.mul_mem (L.mul_mem (L.inv_mem (hCL hc₂))
    (hCL hc₁)) hl, ?_⟩).1
  calc c₂⁻¹ * c₁ * l * lyz lySeed * (c₂⁻¹ * c₁ * l)⁻¹
      = c₂⁻¹ * (c₁ * (l * lyz lySeed * l⁻¹) * c₁⁻¹) * c₂ := by group
    _ = c₂⁻¹ * (c₁ * t * c₁⁻¹) * c₂ := by rw [hlt]
    _ = c₂⁻¹ * (c₂ * lyf lySeed * c₂⁻¹) * c₂ := by rw [hc₂f]
    _ = lyf lySeed := by group

end CFSG.AGLEmbedding.R3
