module

public import CFSG.CGT.PushingUpLit.ThmOne.ThreeOneSym
public import CFSG.CGT.PushingUpLit.ThmOne.SubnormalConj
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.CGT.PushingUpLit.ThmOne

open CFSG CFSG.RankThree.PartOne CFSG.CGT.PushingUp CFSG.CGT.PushingUpLit
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem ThreeOneOmega.inf_centralizer_oTwoIn_le {M : Subgroup G} (hM : IsCharacteristicP 2 ↥M) :
    M ⊓ Subgroup.centralizer (oTwoIn M : Set G) ≤ oTwoIn M := by
  rintro g ⟨hgM, hgC⟩
  have hg : (⟨g, hgM⟩ : ↥M) ∈ Subgroup.centralizer (pCore 2 ↥M : Set ↥M) := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have h1 : (h : G) ∈ oTwoIn M := by
      rw [ThreeFromEight.oTwoIn_eq_map]
      exact ⟨h, hh, rfl⟩
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hgC _ h1)
  rw [ThreeFromEight.oTwoIn_eq_map]
  exact ⟨_, hM hg, rfl⟩

theorem isSubnormal_normalizer_of_oTwoIn_le {Y M R : Subgroup G} (hM : IsMaximalTwoLocal M)
    (hMc : IsCharacteristicP 2 ↥M) (hY : IsShortGroup ↥Y) (hYM : Y ≤ M)
    (hsub : (Y.subgroupOf M).IsSubnormal) (hR : IsPGroup 2 R) (hQR : oTwoIn M ≤ R)
    (hRC : R ≤ centralizerModCore Y) :
    Y ≤ Subgroup.normalizer (R : Set G) ∧
      (Y.subgroupOf (Subgroup.normalizer (R : Set G))).IsSubnormal := by
  have hOR : oTwoIn Y ≤ R :=
    (ThreeFromEight.oTwoIn_le_oTwoIn_of_isSubnormal hYM hsub).trans hQR
  have hYR : Y ≤ Subgroup.normalizer (R : Set G) :=
    le_normalizer_of_oTwoIn_le_of_le_centralizerModCore hOR hRC
  refine ⟨hYR, threeThree (U := blockU Y) (Z := R ⊓ Subgroup.centralizer (R : Set G)) hsub
    (normalizer_oTwoIn_eq_of_isMaximalTwoLocal hM) hYR ?_ ?_ hQR ?_ ?_⟩
  · exact le_inf ((blockU_le_oTwoIn Y).trans hOR)
      (Subgroup.le_centralizer_iff.mp (le_centralizer_blockU_of_le_centralizerModCore hY hR hRC))
  · rintro z ⟨-, hzC⟩
    have hzQ : z ∈ Subgroup.centralizer (oTwoIn M : Set G) :=
      Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hQR) hzC
    have hzM : z ∈ M := by
      rw [← normalizer_oTwoIn_eq_of_isMaximalTwoLocal hM]
      exact Subgroup.centralizer_le_normalizer _ hzQ
    exact ThreeOneOmega.inf_centralizer_oTwoIn_le hMc ⟨hzM, hzQ⟩
  · intro g hg z hz
    exact (Subgroup.mem_normalizer_iff.mp
      (mem_normalizer_center hg) z).mp hz
  · intro r hr x hx
    exact commutator_mem_blockU_of_mem_centralizerModCore hY.residual_eq (hRC hr) hx

theorem exists_isSylowOf_isSubnormal_normalizer_inf {Y M H : Subgroup G}
    (hM : IsMaximalTwoLocal M) (hMc : IsCharacteristicP 2 ↥M) (hY : IsShortGroup ↥Y)
    (hYM : Y ≤ M) (hsub : (Y.subgroupOf M).IsSubnormal) (hQH : oTwoIn M ≤ H) :
    ∃ R : Subgroup G, IsSylowOf 2 R (centralizerModCore Y ⊓ H) ∧ oTwoIn M ≤ R ∧
      Y ≤ Subgroup.normalizer (R : Set G) ∧
      (Y.subgroupOf (Subgroup.normalizer (R : Set G) ⊓ H)).IsSubnormal := by
  obtain ⟨R, hR, hQR⟩ := Nine.exists_isSylowOf_ge (SixThree.isPGroup_oTwoIn M)
    (le_inf (oTwoIn_le_centralizerModCore_of_isSubnormal hY.residual_eq hYM hsub) hQH)
  obtain ⟨hYR, hs⟩ := isSubnormal_normalizer_of_oTwoIn_le hM hMc hY hYM hsub hR.2.1 hQR
    (hR.1.trans inf_le_left)
  exact ⟨R, hR, hQR, hYR, CFSG.GroupTheory.isSubnormal_subgroupOf_of_le inf_le_left hs⟩

theorem conjugate_le_sup_inf_centralizer_blockU {M X : Subgroup G} (hMc : IsCharacteristicP 2 ↥M)
    (hX : IsBlockOfInX M X) {m : G} (hm : m ∈ M) :
    conjugate X m ≤ X ⊔ (M ⊓ Subgroup.centralizer (blockU X : Set G)) := by
  have hY : IsBlockOfInX M (conjugate X m) :=
    ⟨ASVolI.burnsideJ4_conjugate_le hX.1 hm, isSubnormal_conjugate hX.2.1 hm,
      inClassX_conjugate hX.2.2 m⟩
  by_cases hYX : conjugate X m = X
  · rw [hYX]
    exact le_sup_left
  · have hc := distinct_blocks_commute_of_isBlockOfInX hMc hX hY (Ne.symm hYX)
    have h1 : conjugate X m ≤ Subgroup.centralizer (X : Set G) := by
      rw [← Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.commutator_comm]
      exact hc
    exact le_sup_of_le_right (le_inf hY.1
      (h1.trans (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr (blockU_le X)))))

theorem exists_conjugate_le_not_isSubnormal {X M H : Subgroup G} (hM : IsMaximalTwoLocal M)
    (hMc : IsCharacteristicP 2 ↥M) (hH : IsMaximalTwoLocal H) (hX : InClassX ↥X) (hXM : X ≤ M)
    (hsub : (X.subgroupOf M).IsSubnormal)
    (hXH : X ⊔ (M ⊓ Subgroup.centralizer (blockU X : Set G)) ≤ H) (hne : H ≠ M) :
    ∃ m ∈ M, conjugate X m ≤ H ∧ ¬ ((conjugate X m).subgroupOf H).IsSubnormal := by
  have hle : ∀ m ∈ M, conjugate X m ≤ H := fun m hm =>
    (conjugate_le_sup_inf_centralizer_blockU hMc ⟨hXM, hsub, hX⟩ hm).trans hXH
  obtain ⟨m, hm, hns⟩ := exists_conjugate_not_isSubnormal hM hH hX hXM hsub
    (le_sup_right.trans hXH) hne hle
  exact ⟨m, hm, hle m hm, hns⟩

end CFSG.CGT.PushingUpLit.ThmOne
