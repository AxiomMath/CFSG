module

public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

theorem sec8t84_ded {G : Type} [Group G] {S L M : Subgroup G} {t : G}
    (hMS : M ≤ S) (hSN : S ≤ normalizer (L : Set G))
    (hC : S ⊓ centralizer (L : Set G) = zpowers t)
    (h : S ≤ M ⊔ centralizer (L : Set G)) : S = M ⊔ zpowers t := by
  let C : Subgroup G := centralizer (L : Set G)
  have hMC : M ≤ normalizer (C : Set G) :=
    (hMS.trans hSN).trans (normalizer_le_normalizer_CE L)
  refine le_antisymm ?_ (sup_le hMS ?_)
  · intro s hs
    have hsMC : s ∈ M ⊔ C := h hs
    rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right M C hMC,
      Set.mem_mul] at hsMC
    obtain ⟨m, hm, c, hc, hmc⟩ := hsMC
    have hcS : c ∈ S := by
      have : c = m⁻¹ * s := by rw [← hmc]; group
      rw [this]
      exact S.mul_mem (S.inv_mem (hMS hm)) hs
    have hcz : c ∈ zpowers t := by
      rw [← hC]
      exact Subgroup.mem_inf.mpr ⟨hcS, hc⟩
    rw [← hmc]
    exact Subgroup.mul_mem_sup hm hcz
  · rw [← hC]
    exact inf_le_left

end CFSG.OddStandard.SmallF3.Omega
