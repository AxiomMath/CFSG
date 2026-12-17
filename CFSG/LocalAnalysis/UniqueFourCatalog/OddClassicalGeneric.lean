module

public import CFSG.RankThree.PartTwo.Census.QuotientWitness
public import CFSG.LocalAnalysis.RankThreeEvenClassification.QuasisimpleCore
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.LocalAnalysis.UniqueFourCatalog

theorem not_isCharTwoType_quotient_of_quasisimple {H : Type} [Group H] [Finite H]
    (N : Subgroup H) [N.Normal] (hNc : N ≤ Subgroup.center H) {t : H} (htN : t ∉ N)
    (ht2 : t ^ 2 ∈ N) {J : Subgroup H} (hJt : ∀ j ∈ J, j * t = t * j)
    (hJn : ∀ g : H, g * t = t * g → ∀ j ∈ J, g * j * g⁻¹ ∈ J) (hJN : J ⊓ N = ⊥)
    (hq : CFSG.Open.IsQuasisimple ↥J) : ¬ CFSG.Open.IsCharTwoType (H ⧸ N) := by
  have hpJ : Group.IsPerfect ↥J := ⟨hq.1⟩
  have hperf : ⁅J, J⁆ = J := by
    have hJtop : (⊤ : Subgroup J).map J.subtype = J := by
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    conv_lhs => rw [← hJtop]
    rw [← Subgroup.map_commutator, ← commutator_def, hpJ.commutator_eq_top, hJtop]
  have hJ2 : ∀ M : Subgroup H, M ≤ J → (∀ g ∈ J, ∀ m ∈ M, g * m * g⁻¹ ∈ M) →
      IsPGroup 2 M → M ≤ Subgroup.centralizer (J : Set H) := by
    intro M hMJ hMn hM2
    have hnormal : (M.subgroupOf J).Normal := ⟨fun a ha g => hMn g g.2 a ha⟩
    have hpM : IsPGroup 2 (M.subgroupOf J) := by
      intro x
      obtain ⟨k, hk⟩ := hM2 ⟨((x : J) : H), x.2⟩
      refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
      have := congrArg Subtype.val hk
      simpa using this
    have hcenter :=
      CFSG.RankThreeEvenClassification.Helpers.normal_pSubgroup_le_center_of_quasisimple
        hq 2 Nat.prime_two (M.subgroupOf J) hnormal hpM
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hcx := hcenter (show (⟨x, hMJ hx⟩ : J) ∈ M.subgroupOf J from hx)
    have hc := Subgroup.mem_center_iff.mp hcx ⟨y, hy⟩
    exact congrArg Subtype.val hc
  refine CFSG.RankThree.PartTwo.Census.not_isCharTwoType_quotient N htN ht2
    (K := Subgroup.centralizer {t}) (J := J)
    (fun k hk => ?_) (fun g hg k hk => ?_) (fun j hj => ?_) (fun g hg j hj => ?_) hJN hperf hJ2
    (CFSG.RankThreeEvenClassification.Helpers.quasisimple_not_isPGroup ↥J hq 2 Nat.prime_two)
  · rw [Subgroup.mem_centralizer_singleton_iff] at hk
    rw [hk, mul_inv_cancel_right, mul_inv_cancel]
    exact N.one_mem
  · rw [Subgroup.mem_centralizer_singleton_iff] at hk ⊢
    exact conj_mem_centralizer_of_mem_center N hNc hg hk
  · rw [Subgroup.mem_centralizer_singleton_iff]
    exact hJt j hj
  · rw [Subgroup.mem_centralizer_singleton_iff] at hg
    exact hJn g hg j hj

end CFSG.LocalAnalysis.UniqueFourCatalog
