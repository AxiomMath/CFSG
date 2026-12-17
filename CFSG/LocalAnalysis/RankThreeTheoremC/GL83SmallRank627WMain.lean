module

public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank627WDefs
public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank65Defs
public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank632Defs
public import CFSG.RankThree.PartTwo.KFacts.KS44OutSz
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank632StepA
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank632StepB
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank632StepC
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank65Main
import CFSG.LocalAnalysis.RankThreeUC.TheoremDClauseCCore
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.GroupTheory.GroupAction.Basic
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers Subgroup
open CFSG.RankThree.PartTwo.KFacts

variable {G : Type} [Group G] [Finite G]

private theorem isKleinOrQ8Central_w (h627 : GL83SmallRankProp627W G) {P : Sylow 3 G}
    {M : Subgroup G} (hs : SmallRankSituation G 3 P M) {x : G} (hx : SmallRankPoint P M x)
    {T : Subgroup G} (hT : SmallRankSylowTwo P M T) :
    IsKleinOrQ8Central (T ⊓ centralizer ({x} : Set G)) := by
  rcases (h627 3 P M hs).2 x hx T hT with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

private theorem exists_smallRank3Data_w (hS : Setting G) (hU0 : FullCoreLocal G)
    (h627 : GL83SmallRankProp627W G) {P : Sylow 3 G} {M : Subgroup G}
    (hs : SmallRankSituation G 3 P M) :
    ∃ (x z g : G) (T : Subgroup G), SmallRank3Data P M x z g T := by
  obtain ⟨x, hx⟩ := exists_smallRankPoint hS hU0 hs.mem_sigmaA hs.isCoreMaxLocal
    hs.not_gamma_one_le hs.largeObstruction_empty
  have hP : (P : Subgroup G) ≠ ⊥ := fun h => hx.ne_one (by simpa [h] using hx.mem)
  obtain ⟨z, hz⟩ := exists_smallRankCentral_of_ne_bot_step0 hP
  obtain ⟨T, hT⟩ := exists_smallRankSylowTwo hS hs.mem_sigmaA hs.isCoreMaxLocal
  obtain ⟨g, hgP, hg⟩ := exists_transvection_step0 hS hs hx hz
  have hKQ := isKleinOrQ8Central_w h627 hs hx hT
  have hnc := not_le_centralizer_step0 hS hs hx hz hT
  have hcyc := isCyclic_inf_centralizer_of_isKleinOrQ8Central hKQ hz.pow_eq_one
    (mem_normalizer_inf_centralizer_step0 hx hz hT) hnc
  refine ⟨x, z, g, T, hx, hz, hT, hgP, hg, hKQ, hnc, NearCyclic.of_isKleinOrQ8Central hKQ, ?_⟩
  rwa [centralizer_zpowers_sup, ← inf_assoc]

theorem prop632_of_prop627W (hKP : KPSz)
    (hK : SmallRankConstraintKFact3) (hS : Setting G) (hU0 : FullCoreLocal G)
    (h : GL83SmallRankProp627W G) : GL83SmallRankProp632 G := by
  intro P M hs
  obtain ⟨x, z, g, T, hd⟩ := exists_smallRank3Data_w hS hU0 h hs
  have hO3 := no_normal_index_three_of_situation hS hU0 hs
  have hD := isSolvable_primeCore_of_data hKP hS hs hd hO3
  obtain ⟨e⟩ := nonempty_mulEquiv_wreath_of_data hS hs hd
  have hQ := isSolvable_quotient_of_kfact hK hS hU0 hs hd.point e
  exact ⟨isSolvable_of_primeCore_of_quotient hD hQ, ⟨e⟩⟩

theorem fitting_inf_eq_bot_of_prop65 {P : Sylow 3 G} {M : Subgroup G} {x z : G}
    (h : Setup65 G P M x z) (h65 : GL83SmallRankProp65 G) :
    CFSG.fittingSubgroupOf (rankThreePrimeCore 2 (rankThreePrimeCore 3
      (centralizer ({x} : Set G)))) ⊓ M = ⊥ := by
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
    SmallRankE3.fit3_mem_normalizer_primeCore 2 D (hDspec.2.1 hc)
  have hOF : normalizer (O : Set G) ≤ normalizer (F : Set G) :=
    fit3_normalizer_le_of_characteristic (CFSG.fittingSubgroup O)
  have := Goldschmidt.Sec8.isNilpotent_fittingSubgroupOf O
  obtain ⟨Q, hQp, hQF, hgQ, hFQ⟩ := sr628_exists_pGroup hgF hgo
  have hCQ : C ≤ normalizer (Q : Set G) := hCO.trans (hOF.trans hFQ)
  have hFO : F ≤ O := Subgroup.map_subtype_le _
  have hxz : x * z = z * x := mem_centralizer_iff.mp h.central.centralizes x h.point.mem
  have hBC : zpowers x ⊔ zpowers z ≤ C :=
    sup_le (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl))
      (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr hxz.symm))
  have hPM : (P : Subgroup G) ≤ M :=
    (sylow_le_of_isCoreMaxLocal h.setting h.situation.mem_sigmaA h.situation.isCoreMaxLocal).1
  have hBM : zpowers x ⊔ zpowers z ≤ M :=
    (sup_le (zpowers_le.mpr h.point.mem) (zpowers_le.mpr h.central.mem)).trans hPM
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
    h65 P M h.situation h.solvable h.wreath x z h.point h.central (Q ⊓ M) inf_le_right hQ₁ne
      hcop hBQ₁
  have hQM : Q ≤ M := by
    by_contra hQM
    have hlt : Q ⊓ M < Q :=
      lt_of_le_of_ne inf_le_left fun heq => hQM (heq.symm.le.trans inf_le_right)
    obtain ⟨y, hyQ, hyN, hyY⟩ := kx_exists_mem_normalizer_not_mem_of_lt hQp hlt
    exact hyY ⟨hyQ, hN₁ hyN⟩
  rw [inf_eq_left.mpr hQM] at hN₁
  exact h.point.not_centralizer_le (hCQ.trans hN₁)

theorem prop627_of_prop627W (hKP : KPSz)
    (hK : SmallRankConstraintKFact3) (hK1 : KFactRankTwoUniqueness)
    (hK2 : KFactRankThreeStructure) (hS : Setting G) (hU0 : FullCoreLocal G)
    (h : GL83SmallRankProp627W G) : GL83SmallRankProp627 G := by
  intro p P M hs
  obtain ⟨rfl, hpt⟩ := h p P M hs
  refine ⟨rfl, fun x hx T hT => ?_⟩
  rcases hpt x hx T hT with h1 | ⟨h2, h3⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h2, h3, ?_⟩
    obtain ⟨hsolv, he⟩ := prop632_of_prop627W hKP hK hS hU0 h P M hs
    have hP : (P : Subgroup G) ≠ ⊥ := fun h0 => hx.ne_one (by simpa [h0] using hx.mem)
    obtain ⟨z, hz⟩ := exists_smallRankCentral_of_ne_bot_step0 hP
    exact fitting_inf_eq_bot_of_prop65 ⟨hS, hU0, hs, hsolv, he, hx, hz⟩
      (prop65_of_kfacts hS hU0 hK1 hK2)

end CFSG.LocalAnalysis.RankThreeTheoremC
