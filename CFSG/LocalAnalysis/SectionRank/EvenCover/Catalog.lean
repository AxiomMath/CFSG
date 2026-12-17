module

public import CFSG.LocalAnalysis.SectionRank.EvenCover.Symplectic
public import CFSG.LocalAnalysis.SectionRank.EvenCover.Orthogonal
public import CFSG.LocalAnalysis.SectionRank.EvenCover.UnitaryThree
public import CFSG.LocalAnalysis.SectionRank.QuasisimpleCatalog
public import Certificates.Certificate113
public import Certificates.Certificate114
public import Certificates.Certificate117
public import CFSG.ClassicalGroups.Symplectic.Model
public import CFSG.LocalAnalysis.SectionRank.Framework.SylowRank
public import CFSG.LocalAnalysis.SectionRank.SporadicCover
public import CFSG.Sporadic.Th.F2Spec
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection3.theorem_3_4
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection4.Defs
public import Std.Tactic.BVDecide.Normalize.Prop

public section

namespace CFSG.SectionRank.EvenCover

open CFSG.Assembly.LowTwoRank

theorem catalog_classical_even
    : CatalogClassicalEvenHyp := by
  intro L _ _ hL hSQT hodd t n f h
  cases t with
  | PSL => exact even_linear_odd_cover_catalog_step hL hSQT hodd h
  | PSU =>
    obtain rfl := even_unitary_SQT_degree_three_bound hL hSQT hodd h
    exact even_unitary_three_odd_cover_catalog_step hL hSQT hodd h
  | PSp => exact (even_symplectic_odd_cover_catalog_step hL hodd h).2 hSQT
  | POmegaOdd => exact (h.1.2.2.2 rfl).elim
  | POmegaPlus => exact (even_split_orthogonal_odd_cover_catalog_step hL hodd h).2 hSQT
  | POmegaMinus => exact (even_nonsplit_orthogonal_odd_cover_catalog_step hL hodd h).2 hSQT
  | _ => exact h.2.elim

end CFSG.SectionRank.EvenCover

end

namespace CFSG.ASVolI

public theorem burnsideTA12_pRank_three_cover_alternating {n : ℕ} (hn6 : 6 ≤ n) (hn8 : n ≤ 8)
    {K : Type} [Group K] [Finite K] [Group.IsPerfect K]
    (π : K →* alternatingGroup (Fin n)) (hπ : Function.Surjective π)
    (hC : π.ker ≤ Subgroup.center K) : CFSG.pRank 3 K = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨Q₀, hQ₀⟩ := CFSG.SectionRank.exists_sylow_eq_sylowThreeAlt hn6 hn8
  obtain ⟨P, hP⟩ := Sylow.mapSurjective_surjective hπ 3 Q₀
  have hmap : (P : Subgroup K).map π = (Q₀ : Subgroup (alternatingGroup (Fin n))) := by
    rw [← Sylow.coe_mapSurjective hπ P, hP]
  have hQel : CFSG.Open.IsElemAbelian 3 (Q₀ : Subgroup (alternatingGroup (Fin n))) :=
    hQ₀ ▸ CFSG.SectionRank.isElemAbelian_sylowThreeAlt hn6
  have hQcard : Nat.card (Q₀ : Subgroup (alternatingGroup (Fin n))) = 3 ^ 2 :=
    hQ₀ ▸ CFSG.SectionRank.card_sylowThreeAlt hn6
  obtain ⟨C⟩ : Nonempty (Sylow 3 π.ker) := inferInstance
  obtain ⟨-, hCle⟩ :=
    CFSG.ShultStronglyClosedTI.central_cover_elementary_rank_two_sylow_kernel_bound
      π hπ hC C Q₀ hQel hQcard
  set A : Subgroup K := (C : Subgroup π.ker).map π.ker.subtype
  have hAZ : A ≤ Subgroup.center K := (Subgroup.map_subtype_le _).trans hC
  have hAP : A ≤ (P : Subgroup K) :=
    CFSG.ShultStronglyClosedTI.central_pSubgroup_le_sylow P A hAZ (C.isPGroup.map π.ker.subtype)
  have hker := CFSG.ShultStronglyClosedTI.central_kernel_sylow_restriction π hC C P
  have hder := CFSG.ShultStronglyClosedTI.central_kernel_sylow_restriction_le_derived π hC C P
  have hkercard :
      Nat.card (π.subgroupMap (P : Subgroup K)).ker = Nat.card (C : Subgroup π.ker) := by
    rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAP).toEquiv]
    exact (Nat.card_congr ((C : Subgroup π.ker).equivMapOfInjective π.ker.subtype
      Subtype.coe_injective).toEquiv).symm
  have hcardP : Nat.card (P : Subgroup K) = 3 ^ 2 * Nat.card (C : Subgroup π.ker) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (π.subgroupMap (P : Subgroup K)).ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
        (MonoidHom.subgroupMap_surjective π (P : Subgroup K))).toEquiv,
      Nat.card_congr (MulEquiv.subgroupCongr hmap).toEquiv, hQcard, hkercard]
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 C.isPGroup
  have hk1 : k ≤ 1 := by
    by_contra h
    push Not at h
    have : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) h
    omega
  rw [CFSG.SectionRank.pRank_eq_open_pRank_top, ← (CFSG.SectionRank.pRank_sylow P).1]
  apply le_antisymm
  · refine CFSG.SectionRank.pRank_le (by norm_num) fun E hEP hE => ?_
    by_contra hlt
    push Not at hlt
    have hEle : Nat.card E ≤ Nat.card (P : Subgroup K) := Subgroup.card_le_of_le hEP
    interval_cases k
    · rw [hk] at hcardP
      omega
    · rw [hk] at hcardP
      have hdvd : Nat.card E ∣ 27 := by
        have := Subgroup.card_dvd_of_le hEP
        rwa [show Nat.card (P : Subgroup K) = 27 by omega] at this
      have hE27 : Nat.card E = 27 := by
        have h27 : Nat.card E ≤ 27 := Nat.le_of_dvd (by norm_num) hdvd
        generalize Nat.card E = d at hdvd h27 hlt
        interval_cases d <;> omega
      have hEP' : E = (P : Subgroup K) :=
        Subgroup.eq_of_le_of_card_ge hEP (by omega)
      have hcomm : IsMulCommutative ↥(P : Subgroup K) := hEP' ▸ hE.1
      have hbot : (π.subgroupMap (P : Subgroup K)).ker ≤ ⊥ := by
        have := hder
        rwa [commutator_eq_bot] at this
      have h1 : Nat.card (π.subgroupMap (P : Subgroup K)).ker = 1 := by
        rw [le_bot_iff.mp hbot]
        exact Subgroup.card_bot
      omega
  · by_contra hlt
    push Not at hlt
    have hnc : ¬ IsCyclic ↥(P : Subgroup K) := by
      intro hcyc
      have h1 : IsCyclic ↥((P : Subgroup K).map π) :=
        isCyclic_of_surjective (π.subgroupMap (P : Subgroup K))
          (MonoidHom.subgroupMap_surjective π (P : Subgroup K))
      rw [hmap] at h1
      obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.1 h1
      have hg3 : g ^ 3 = 1 := Subtype.ext (hQel.2 _ g.2)
      have := orderOf_dvd_of_pow_eq_one hg3
      rw [hg, hQcard] at this
      omega
    have : Fact (IsPGroup 3 ↥(P : Subgroup K)) := ⟨P.isPGroup⟩
    obtain ⟨S, -, hScard, hSel⟩ := CFSG.lemma_4_5_a (p := 3) (by norm_num) hnc
    have hSel' := (CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian 3 S).1 hSel
    have h2 := CFSG.SectionRank.le_pRank (by norm_num : 1 < 3)
      (Subgroup.map_subtype_le S)
      (CFSG.SectionRank.isElemAbelian_map hSel' (P : Subgroup K).subtype)
      (by rw [Subgroup.card_map_of_injective (P : Subgroup K).subtype_injective, hScard])
    omega

end CFSG.ASVolI
