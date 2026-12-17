module

public import CFSG.LocalAnalysis.RankThreeUC.TheoremDClauseCCore
public import CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Delta
public import CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Main
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers Subgroup

variable {G : Type} [Group G] [Finite G]

theorem fitting628_three (hS : Setting G) (hU0 : FullCoreLocal G)
    (hK1 : KFactRankTwoUniqueness) (hK2 : KFactRankThreeStructure)
    (hL62 : GL83SmallRankLemma62At3 G) {P M x z T}
    (hf : Prop627Failure G 3 P M x z T)
    (hR : Nonempty (↥(smallRankR x z T) ≃* QuaternionGroup 2)) :
    CFSG.fittingSubgroupOf (rankThreePrimeCore 2 (smallRankD 3 x)) ⊓ M = ⊥ := by
  have hα : HasPrimeConstraint (G := M) 3 :=
    (hL62 hS hU0 P M hf.situation x z hf.point hf.central).resolve_right
      (lemma628_ii_three hS hU0 hf hR)
  show CFSG.fittingSubgroupOf (rankThreePrimeCore 2 (rankThreePrimeCore 3
    (centralizer ({x} : Set G)))) ⊓ M = ⊥
  set C : Subgroup G := centralizer ({x} : Set G)
  set D : Subgroup G := rankThreePrimeCore 3 C
  set O : Subgroup G := rankThreePrimeCore 2 D
  set F : Subgroup G := CFSG.fittingSubgroupOf O
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd
    (show Nat.card ↥(F ⊓ M) ≠ 1 from fun h1 => hne (Subgroup.eq_bot_of_card_eq _ h1))
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hqd
  have hgo : orderOf (g : G) = q := by rw [Subgroup.orderOf_coe]; exact hg
  have hgF : (g : G) ∈ F := g.2.1
  have hgM : (g : G) ∈ M := g.2.2
  have hDspec := CFSG.LocalAnalysis.RankThreeUC.rankThreePrimeCore_spec 3 C
  have hOspec := CFSG.LocalAnalysis.RankThreeUC.rankThreePrimeCore_spec 2 D
  have hCO : C ≤ normalizer (O : Set G) := fun c hc =>
    fit3_mem_normalizer_primeCore 2 D (hDspec.2.1 hc)
  have hOF : normalizer (O : Set G) ≤ normalizer (F : Set G) :=
    fit3_normalizer_le_of_characteristic (CFSG.fittingSubgroup O)
  have := Goldschmidt.Sec8.isNilpotent_fittingSubgroupOf O
  obtain ⟨Q, hQp, hQF, hgQ, hFQ⟩ := sr628_exists_pGroup hgF hgo
  have hCQ : C ≤ normalizer (Q : Set G) := hCO.trans (hOF.trans hFQ)
  have hFO : F ≤ O := Subgroup.map_subtype_le _
  have hxz : x * z = z * x := mem_centralizer_iff.mp hf.central.centralizes x hf.point.mem
  have hBC : zpowers x ⊔ zpowers z ≤ C :=
    sup_le (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl))
      (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr hxz.symm))
  have hPM : (P : Subgroup G) ≤ M :=
    (sylow_le_of_isCoreMaxLocal hS hf.situation.mem_sigmaA hf.situation.isCoreMaxLocal).1
  have hBM : zpowers x ⊔ zpowers z ≤ M :=
    (sup_le (zpowers_le.mpr hf.point.mem) (zpowers_le.mpr hf.central.mem)).trans hPM
  have hBQ₁ : zpowers x ⊔ zpowers z ≤ normalizer ((Q ⊓ M : Subgroup G) : Set G) :=
    (le_inf (hBC.trans hCQ) (hBM.trans le_normalizer)).trans inf_normalizer_le_normalizer_inf
  have hQ₁ne : Q ⊓ M ≠ ⊥ := by
    intro hbot
    have hmem : (g : G) ∈ (⊥ : Subgroup G) := hbot ▸ (⟨hgQ, hgM⟩ : (g : G) ∈ Q ⊓ M)
    rw [Subgroup.mem_bot] at hmem
    have h1 : orderOf (g : G) = 1 := by rw [hmem, orderOf_one]
    exact hq.one_lt.ne' (hgo.symm.trans h1)
  have hcop : Nat.Coprime (Nat.card ↥(Q ⊓ M)) 6 := by
    have hdvd : Nat.card ↥(Q ⊓ M) ∣ Nat.card O :=
      Subgroup.card_dvd_of_le ((inf_le_left.trans hQF).trans hFO)
    have hdvd' : Nat.card O ∣ Nat.card D := Subgroup.card_dvd_of_le hOspec.1
    have h2 : Nat.Coprime (Nat.card ↥(Q ⊓ M)) 2 :=
      (Nat.Coprime.coprime_dvd_right hdvd hOspec.2.2).symm
    have h3 : Nat.Coprime (Nat.card ↥(Q ⊓ M)) 3 :=
      (Nat.Coprime.coprime_dvd_right (hdvd.trans hdvd') hDspec.2.2).symm
    exact (show (6 : ℕ) = 2 * 3 by norm_num) ▸ Nat.Coprime.mul_right h2 h3
  have hN₁ : normalizer ((Q ⊓ M : Subgroup G) : Set G) ≤ M :=
    prop65Alpha_of_kfacts hS hU0 hK1 hK2 P M hf.situation hα x z hf.point hf.central
      (Q ⊓ M) inf_le_right hQ₁ne hcop hBQ₁
  have hQM : Q ≤ M := by
    by_contra hQM
    have hlt : Q ⊓ M < Q :=
      lt_of_le_of_ne inf_le_left fun heq => hQM (heq.symm.le.trans inf_le_right)
    obtain ⟨y, hyQ, hyN, hyY⟩ := kx_exists_mem_normalizer_not_mem_of_lt hQp hlt
    exact hyY ⟨hyQ, hN₁ hyN⟩
  rw [inf_eq_left.mpr hQM] at hN₁
  exact hf.point.not_centralizer_le (hCQ.trans hN₁)


end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3
