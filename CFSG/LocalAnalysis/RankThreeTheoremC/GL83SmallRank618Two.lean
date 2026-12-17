module

import CFSG.LocalAnalysis.RankThreeUC.TheoremDClauseCCore
import CFSG.Milestones.OO_odd_order_solvable
public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank627Defs
import CFSG.Mathlib.GroupTheory.Solvable

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC

open CFSG.Open Subgroup

variable {G : Type} [Group G] [Finite G]

private theorem two618_isSolvable_centralizer {M : Subgroup G} (hsolv : Group.IsSolvable M)
    {b : G} (hcov : centralizer ({b} : Set G) ≤ (M ⊓ centralizer ({b} : Set G)) ⊔
      rankThreePrimeCore 2 (rankThreePrimeCore 3 (centralizer ({b} : Set G)))) :
    Group.IsSolvable (centralizer ({b} : Set G)) := by
  set C : Subgroup G := centralizer ({b} : Set G)
  set N₃ : Subgroup G := rankThreePrimeCore 3 C
  set N : Subgroup G := rankThreePrimeCore 2 N₃
  obtain ⟨hN₃C, hCN₃, -⟩ := CFSG.LocalAnalysis.RankThreeUC.rankThreePrimeCore_spec 3 C
  obtain ⟨hNN₃, -, hNcop⟩ := CFSG.LocalAnalysis.RankThreeUC.rankThreePrimeCore_spec 2 N₃
  have hCN : C ≤ normalizer (N : Set G) := fun g hg =>
    SmallRankE3.fit3_mem_normalizer_primeCore 2 N₃ (hCN₃ hg)
  have hNsolv : Group.IsSolvable N :=
    CFSG.Milestones.odd_order_solvable (Nat.coprime_two_left.mp hNcop)
  have hKsolv : Group.IsSolvable (M ⊓ C : Subgroup G) := Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion (inf_le_left : M ⊓ C ≤ M)) (Subgroup.inclusion_injective _)
  have hsup : (M ⊓ C) ⊔ N = C :=
    le_antisymm (sup_le inf_le_right (hNN₃.trans hN₃C)) hcov
  have h := isSolvable_sup_of_isSolvable_normalizing hKsolv hNsolv (inf_le_right.trans hCN)
  rwa [hsup] at h

omit [Finite G] in
private theorem two618_false_of_solvable_covering {C K Q : Subgroup G} (hC : Group.IsSolvable C)
    (hQK : Q ≤ K) (hQn : (Q.subgroupOf K).Normal) (hperf : ⁅K, K⁆ = K) (hlt : Q < K)
    (hcov : ∀ k ∈ K, ∃ q ∈ Q, q * k ∈ C) : False := by
  have : (Q.subgroupOf K).Normal := hQn
  let φ : ↥(K ⊓ C) →* ↥K ⧸ Q.subgroupOf K :=
    (QuotientGroup.mk' (Q.subgroupOf K)).comp (Subgroup.inclusion inf_le_left)
  have hφ : Function.Surjective φ := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H k =>
      obtain ⟨q, hq, hqk⟩ := hcov k k.2
      refine ⟨⟨q * k, K.mul_mem (hQK hq) k.2, hqk⟩, ?_⟩
      have hq1 : (QuotientGroup.mk (⟨q, hQK hq⟩ : ↥K) : ↥K ⧸ Q.subgroupOf K) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hq)
      calc φ ⟨q * k, K.mul_mem (hQK hq) k.2, hqk⟩
          = QuotientGroup.mk ((⟨q, hQK hq⟩ : ↥K) * k) := rfl
        _ = QuotientGroup.mk (⟨q, hQK hq⟩ : ↥K) * QuotientGroup.mk k := QuotientGroup.mk_mul _ _ _
        _ = QuotientGroup.mk k := by rw [hq1, one_mul]
  have hKC : Group.IsSolvable ↥(K ⊓ C) := Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion (inf_le_right : K ⊓ C ≤ C)) (Subgroup.inclusion_injective _)
  have hbar : Group.IsSolvable (↥K ⧸ Q.subgroupOf K) := Group.isSolvable_of_surjective hφ
  have hnt : Nontrivial (↥K ⧸ Q.subgroupOf K) := by
    obtain ⟨k, hkK, hkQ⟩ := exists_mem_notMem_of_lt hlt
    refine ⟨⟨QuotientGroup.mk ⟨k, hkK⟩, 1, fun h => hkQ ?_⟩⟩
    exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp h)
  have hK' : commutator ↥K = ⊤ := by
    apply Subgroup.map_injective K.subtype_injective
    rw [Subgroup.map_subtype_commutator, hperf, Subgroup.map_top, Subgroup.range_subtype]
  have hbar' : commutator (↥K ⧸ Q.subgroupOf K) = ⊤ := by
    have h := Subgroup.map_commutator (H₁ := (⊤ : Subgroup ↥K)) (H₂ := ⊤)
      (QuotientGroup.mk' (Q.subgroupOf K))
    rw [← commutator_def, hK', Subgroup.map_top,
      MonoidHom.range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h
    exact h.symm
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial (↥K ⧸ Q.subgroupOf K)).ne hbar'

theorem false_of_caseTwo {M : Subgroup G} (hsolv : Group.IsSolvable M) {b : G} {T : Subgroup G}
    (hcase : SmallRankCaseTwo M b T) {K Q : Subgroup G} (hQK : Q ≤ K)
    (hQn : (Q.subgroupOf K).Normal) (hperf : ⁅K, K⁆ = K) (hlt : Q < K)
    (hmax : ∀ N : Subgroup G, N ≤ K → (N.subgroupOf K).Normal → Q ≤ N → N = Q ∨ N = K)
    (hcov : ∀ k ∈ K, ∃ q ∈ Q, q * k ∈ centralizer ({b} : Set G)) : False := by
  let _ := hmax
  obtain ⟨-, hcover, -⟩ := hcase
  exact two618_false_of_solvable_covering (two618_isSolvable_centralizer hsolv hcover) hQK hQn
    hperf hlt hcov

end CFSG.LocalAnalysis.RankThreeTheoremC
