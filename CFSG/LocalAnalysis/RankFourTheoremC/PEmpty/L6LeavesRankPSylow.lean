module

public import Mathlib.GroupTheory.Sylow
import CFSG.Mathlib.GroupTheory.Sylow
import CFSG.Shared.Mathlib.GroupTheory.Sylow_4

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.RankP

open Subgroup

theorem exists_sylow_normalized {X : Type*} [Group X] [Finite X] {f : ℕ} [Fact f.Prime]
    (N : Subgroup X) [N.Normal] {y : X} (hy : y ^ f = 1) :
    ∃ E : Subgroup X, E ≤ N ∧ IsPGroup f E ∧
      (∀ Q : Subgroup X, Q ≤ N → IsPGroup f Q → E ≤ Q → Q = E) ∧
      y ∈ normalizer (E : Set X) ∧
      ∀ g : X, ∃ n ∈ normalizer (E : Set X), ∃ o ∈ N, g = n * o := by
  have hzp : IsPGroup f (zpowers y) := fun g => ⟨1, by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, pow_one, ← hk, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast, hy, one_zpow]⟩
  obtain ⟨F, hF⟩ := hzp.exists_le_sylow
  obtain ⟨S, hS⟩ := exists_sylow_inf_normal F N
  have hyF : y ∈ (F : Subgroup X) := hF (Subgroup.mem_zpowers y)
  refine ⟨(F : Subgroup X) ⊓ N, inf_le_right, F.isPGroup.to_inf_left, ?_, ?_, ?_⟩
  · intro Q hQN hQp hEQ
    have hQ' : IsPGroup f (Q.subgroupOf N) := hQp.comap_of_injective N.subtype N.subtype_injective
    have hSQ : (S : Subgroup N) ≤ Q.subgroupOf N := by
      intro s hs
      have : (s : X) ∈ (F : Subgroup X) ⊓ N := by
        rw [← hS]
        exact ⟨s, hs, rfl⟩
      exact hEQ this
    have hthis : Q.subgroupOf N = (S : Subgroup N) :=
      le_antisymm (S.maximal_isPGroup.2 hQ' hSQ) hSQ
    calc Q = (Q.subgroupOf N).map N.subtype := (Subgroup.map_subgroupOf_eq_of_le hQN).symm
      _ = (S : Subgroup N).map N.subtype := by rw [hthis]
      _ = _ := hS
  · refine Subgroup.mem_normalizer_iff.mpr fun h => ?_
    have hfwd : ∀ z ∈ (F : Subgroup X), ∀ h ∈ (F : Subgroup X) ⊓ N,
        z * h * z⁻¹ ∈ (F : Subgroup X) ⊓ N := fun z hz h hh =>
      ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hz hh.1) (Subgroup.inv_mem _ hz),
        (inferInstance : N.Normal).conj_mem _ hh.2 z⟩
    refine ⟨hfwd y hyF h, fun hh => ?_⟩
    have := hfwd y⁻¹ (Subgroup.inv_mem _ hyF) _ hh
    rwa [show y⁻¹ * (y * h * y⁻¹) * y⁻¹⁻¹ = h by group] at this
  · intro g
    have h1 := Sylow.normalizer_sup_eq_top S
    rw [hS] at h1
    have hg : g ∈ normalizer ((F : Subgroup X) ⊓ N : Subgroup X) ⊔ N := by
      rw [h1]
      exact Subgroup.mem_top g
    obtain ⟨n, hn, o, ho, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    exact ⟨n, hn, o, ho, rfl⟩

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.RankP
