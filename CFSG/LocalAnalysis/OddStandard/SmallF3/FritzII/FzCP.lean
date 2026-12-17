module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.FritzII.FzCRho2
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.OddStandard.SmallF3.FritzII

open Subgroup CFSG.OddStandard.SmallF3.HarrisU33
open scoped commutatorElement Pointwise

variable {G : Type} [Group G] [Finite G] {t : G} {L S : Subgroup G} {x₁ x₂ lam rho : G}

private theorem fzc_P_le_R (hs : FzCSteps t L S x₁ x₂ lam rho) :
    fzP t x₁ x₂ rho ≤ fzR t x₁ x₂ := by
  rw [fzP, fzc_Q_eq hs]
  exact (Subgroup.le_normalizer_iff_commutator_le_left (H := zpowers rho)
    (K := fzR t x₁ x₂)).mp (Subgroup.zpowers_le.mpr (fzc_rho_mem_normalizer_R hs))

theorem fzc_rho_norm_P (hs : FzCSteps t L S x₁ x₂ lam rho) {x : G}
    (hx : x ∈ fzP t x₁ x₂ rho) : rho * x * rho⁻¹ ∈ fzP t x₁ x₂ rho := by
  rw [fzP, fzc_Q_eq hs] at hx ⊢
  exact (Subgroup.mem_normalizer_iff.mp
    (Subgroup.normalizer_commutator_ge_right (H₁ := fzR t x₁ x₂)
      (H₂ := zpowers rho) (Subgroup.mem_zpowers rho)) x).mp hx

theorem fzc_lam_norm_P (hs : FzCSteps t L S x₁ x₂ lam rho) {x : G}
    (hx : x ∈ fzP t x₁ x₂ rho) : lam * x * lam⁻¹ ∈ fzP t x₁ x₂ rho := by
  rw [fzP, fzc_Q_eq hs] at hx ⊢
  refine fzc_comm_conj_mem (H := fzR t x₁ x₂) (ρ := rho) (g := lam) ?_ ?_ hx
  · intro y hy
    exact fzc_lam_norm_R hs hy
  · rw [hs.ctx.lam_rho]
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers rho)

theorem fzc_P_normal_R (hs : FzCSteps t L S x₁ x₂ lam rho) {r : G} (hr : r ∈ fzR t x₁ x₂)
    {x : G} (hx : x ∈ fzP t x₁ x₂ rho) : r * x * r⁻¹ ∈ fzP t x₁ x₂ rho := by
  rw [fzP, fzc_Q_eq hs] at hx ⊢
  exact (Subgroup.mem_normalizer_iff.mp
    (Subgroup.normalizer_commutator_ge_left (H₁ := fzR t x₁ x₂)
      (H₂ := zpowers rho) hr) x).mp hx

theorem fzc_K_invol (hs : FzCSteps t L S x₁ x₂ lam rho) {u : G} (hu : u ∈ twoCore t)
    (hu2 : u * u = 1) (hu1 : u ≠ 1) : u = t := by
  rcases hs.ctx.hyp.eq_one_or_eq u hu (by rw [pow_two]; exact hu2) with h1 | ht
  · exact absurd h1 hu1
  · exact ht

theorem fzc_inf_P_K (hs : FzCSteps t L S x₁ x₂ lam rho) (ht : t ∉ fzP t x₁ x₂ rho) :
    fzP t x₁ x₂ rho ⊓ twoCore t = ⊥ := by
  by_contra hne
  have hXp : IsPGroup 2 (fzP t x₁ x₂ rho ⊓ twoCore t : Subgroup G) :=
    (fzc_K_pGroup t).to_le
      (inf_le_right : fzP t x₁ x₂ rho ⊓ twoCore t ≤ twoCore t)
  obtain ⟨u, huX, huord⟩ := exists_orderOf_eq_two_of_isPGroup hXp hne
  have hu2 : u * u = 1 := by
    rw [← pow_two, ← huord]
    exact pow_orderOf_eq_one u
  have hu1 : u ≠ 1 := by
    intro h
    rw [h, orderOf_one] at huord
    omega
  have hut : u = t := fzc_K_invol hs huX.2 hu2 hu1
  exact ht (hut ▸ huX.1)

theorem fzc_card_P (hs : FzCSteps t L S x₁ x₂ lam rho) (ht : t ∉ fzP t x₁ x₂ rho) :
    Nat.card (fzP t x₁ x₂ rho) * Nat.card (twoCore t) = Nat.card (fzR t x₁ x₂) := by
  rw [fzc_R_eq_PK hs]
  refine (ComponentClassification.AschbacherTheorem5.DeltaGlobal.card_sup_of_inf_eq_bot (M := fzP t x₁ x₂ rho) (X := twoCore t) ?_
    (fzc_inf_P_K hs ht)).symm
  refine (le_sup_left : twoCore t ≤ ctxW t x₁ x₂).trans ((fzc_W_le_R hs).trans ?_)
  exact Subgroup.le_normalizer_iff.mpr (fun r hr x hx => fzc_P_normal_R hs hr hx)

theorem fzc_P_fpf (hs : FzCSteps t L S x₁ x₂ lam rho) (ht : t ∉ fzP t x₁ x₂ rho) {x : G}
    (hx : x ∈ fzP t x₁ x₂ rho) (h : rho * x * rho⁻¹ = x) : x = 1 := by
  have hxR : x ∈ fzR t x₁ x₂ := fzc_P_le_R hs hx
  have hcent : x ∈ Subgroup.centralizer ({rho} : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    have := congrArg (fun z => z * rho) h
    simpa [mul_assoc] using this
  have hxK : x ∈ twoCore t := by
    have hmem : x ∈ fzR t x₁ x₂ ⊓ Subgroup.centralizer ({rho} : Set G) := ⟨hxR, hcent⟩
    rwa [fzc_cent_R_rho hs] at hmem
  have hxbot : x ∈ fzP t x₁ x₂ rho ⊓ twoCore t := ⟨hx, hxK⟩
  rwa [fzc_inf_P_K hs ht, Subgroup.mem_bot] at hxbot

end CFSG.OddStandard.SmallF3.FritzII
