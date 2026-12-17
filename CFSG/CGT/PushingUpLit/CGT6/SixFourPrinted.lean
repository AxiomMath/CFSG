module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.CGT.PushingUpLit.CGT6.SixSixteenPR
public import CFSG.CGT.PushingUpLit.SixThreeV
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.CGT.PushingUpLit.CGT6

open CFSG CFSG.RankThree.PartOne CFSG.CGT.PushingUp CFSG.CGT.PushingUpLit
open CFSG.CGT.PushingUpLit.SixThree
open CFSG.Assembly (KProper InCatalog)
open scoped commutatorElement Pointwise

variable {G : Type} [Group G]

theorem not_comm_of_simple_card_sixty {S : Type*} [Group S] [IsSimpleGroup S] [Finite S]
    (hc : Nat.card S = 60) : ¬ ∀ a b : S, a * b = b * a := by
  intro hcomm
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := S) 2 (by rw [hc]; norm_num)
  have hN : (Subgroup.zpowers s).Normal :=
    ⟨fun n hn g => by rwa [hcomm g n, mul_inv_cancel_right]⟩
  have := hN
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers s) with h | h
  · have hs1 : s = 1 := Subgroup.zpowers_eq_bot.mp h
    rw [hs1, orderOf_one] at hs
    omega
  · have h2 : Nat.card (Subgroup.zpowers s) = Nat.card S := by
      rw [h]
      exact Subgroup.card_top
    rw [Nat.card_zpowers, hs, hc] at h2
    omega

theorem isSubnormal_of_clause [Finite G] {Y R U₀ X : Subgroup G} [R.Normal]
    (hY : IsShortGroup ↥Y) (hcR : Subgroup.centralizer (R : Set G) ≤ R)
    (hR : IsSylowOf 2 R (centralizerModCore Y)) (hU₀2 : IsPGroup 2 U₀)
    (hU : ⁅oTwoIn Y, Y⁆ ≤ U₀) (hYU : Y ≤ Subgroup.normalizer (U₀ : Set G))
    (hYs : (Y.subgroupOf (Subgroup.normalizer (U₀ : Set G))).IsSubnormal) (hYX : Y ≤ X)
    (hXU : X ≤ Subgroup.normalizer ((⁅oTwoIn Y, Y⁆ : Subgroup G) : Set G)) :
    (Y.subgroupOf X).IsSubnormal := by
  have hR2 : IsPGroup 2 R := hR.2.1
  have hU₀C : U₀ ≤ centralizerModCore Y := by
    obtain ⟨hnorm, hcomm, -⟩ :=
      commutator_eq_U_of_isSubnormal hY hU₀2 hYU hYU Subgroup.le_normalizer hYs
    exact fun g hg => ⟨hnorm hg, fun x hx => hcomm (Subgroup.commutator_mem_commutator hg hx)⟩
  have hU₀R : U₀ ≤ R := by
    have hP2 : IsPGroup 2 (R ⊔ U₀ : Subgroup G) := hR2.to_sup_of_normal_left hU₀2
    have hPC : R ⊔ U₀ ≤ centralizerModCore Y := sup_le hR.1 hU₀C
    exact le_sup_right.trans (Nine.le_of_isSylowOf_of_le hR hP2 le_sup_left hPC)
  obtain ⟨hRU, -, -, -⟩ := step_two hY hR2 hcR hR.1
  have hXR : X ≤ Subgroup.normalizer (R : Set G) := by
    rw [Subgroup.normalizer_eq_top R]
    exact le_top
  let A : Subgroup G := actsTrivially X R (⁅oTwoIn Y, Y⁆) hXU
  have hYA : Y ≤ A := fun y hy => by
    refine ⟨hYX hy, fun r hr => ?_⟩
    have h1 : ⁅r, y⁆ ∈ ⁅R, Y⁆ := Subgroup.commutator_mem_commutator hr hy
    rw [hRU] at h1
    rw [← commutatorElement_inv]
    exact (⁅oTwoIn Y, Y⁆).inv_mem h1
  have hAX : A ≤ X := fun a ha => ha.1
  have hXA : X ≤ Subgroup.normalizer (A : Set G) := fun g hg =>
    Subgroup.mem_normalizer_iff.mpr fun h =>
      ⟨fun hh => conj_mem_actsTrivially hXR hXU hg hh, fun hh => by
        have := conj_mem_actsTrivially hXR hXU (X.inv_mem hg) hh
        simpa [mul_assoc] using this⟩
  have hconj : ∀ a ∈ A, ∀ u ∈ U₀, a * u * a⁻¹ ∈ U₀ := by
    intro a ha u hu
    have h1 : ⁅a, u⁆ ∈ ⁅oTwoIn Y, Y⁆ := ha.2 u (hU₀R hu)
    have e : a * u * a⁻¹ = ⁅a, u⁆ * u := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact U₀.mul_mem (hU h1) hu
  have hAN : A ≤ Subgroup.normalizer (U₀ : Set G) := fun a ha =>
    Subgroup.mem_normalizer_iff.mpr fun u =>
      ⟨hconj a ha u, fun hu => by
        have := hconj a⁻¹ (A.inv_mem ha) _ hu
        simpa [mul_assoc] using this⟩
  have hYsA : (Y.subgroupOf A).IsSubnormal :=
    CFSG.GroupTheory.isSubnormal_subgroupOf_of_le hAN hYs
  have hAsX : (A.subgroupOf X).IsSubnormal :=
    ((Subgroup.normal_subgroupOf_iff_le_normalizer hAX).mpr hXA).isSubnormal
  exact fj_isSubnormal_subgroupOf_trans hYA hAX hYsA hAsX

end CFSG.CGT.PushingUpLit.CGT6
