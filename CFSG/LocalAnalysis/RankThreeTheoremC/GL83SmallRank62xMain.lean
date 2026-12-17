module

public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank62xDefs
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank62xFinal
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank627Good
import CFSG.LocalAnalysis.RankThreeUC.TheoremDClauseCCore
import CFSG.FeitThompson.OddOrderTheorem
public import CFSG.LieType.BorelTits.Basic
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueKProperGroups
import CFSG.Shared.FeitThompson.OddOrderTheorem_11

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

private theorem main62x_exists_central {p : ℕ} [Fact p.Prime] {P : Sylow p G}
    (hP : (P : Subgroup G) ≠ ⊥) : ∃ z : G, SmallRankCentral P z := by
  have hnt : Nontrivial (P : Subgroup G) := (Subgroup.nontrivial_iff_ne_bot _).mpr hP
  have hZ : Nontrivial (center (P : Subgroup G)) := P.isPGroup.center_nontrivial
  have hdvd : p ∣ Nat.card (center (P : Subgroup G)) :=
    (P.isPGroup.to_subgroup _).card_eq_or_dvd.resolve_left fun h =>
      (Finite.one_lt_card_iff_nontrivial.mpr hZ).ne' h
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hc' : orderOf ((c : P) : G) = p := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hc]
  refine ⟨((c : P) : G), (c : P).2, ?_, ?_, ?_⟩
  · rw [mem_centralizer_iff]
    intro h hh
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp c.2 ⟨h, hh⟩)
  · intro h1
    rw [h1, orderOf_one] at hc'
    exact (Fact.out : p.Prime).one_lt.ne hc'
  · have h := pow_orderOf_eq_one ((c : P) : G)
    rwa [hc'] at h

public theorem main62x_isKGroup_centralizer (hS : Setting G) {a : G} (ha : a ≠ 1) :
    CFSG.IsKGroup ↥(centralizer ({a} : Set G)) := by
  have : IsSimpleGroup G := hS.simple
  refine CFSG.ComponentClassification.CatalogueKProper.proper_subgroup_isKGroup
    (CFSG.ComponentClassification.CatalogueKProper.open_isKProper_iff.1 hS.kProper) _ ?_
  intro htop
  have hc : a ∈ center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ centralizer ({a} : Set G) := htop ▸ Subgroup.mem_top g
    exact Subgroup.mem_centralizer_singleton_iff.1 hg
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G) with h | h
  · exact ha (by simpa [h] using hc)
  · obtain ⟨b, c, hbc⟩ := hS.nonab
    exact hbc (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b) c).symm

private theorem main62x_false (hS : Setting G) (hK : KFactAbelianSylowRankThree)
    (h628 : GL83SmallRankLemma628 G) (h629 : GL83SmallRankLemma629 G)
    (h630 : GL83SmallRankLemma630 G) (h631 : GL83SmallRankLemma631 G) {p : ℕ} {P : Sylow p G}
    {M : Subgroup G} {x z : G} {T : Subgroup G} (hf : Prop627Failure G p P M x z T)
    (hcov : SmallRankCover p M x) : False := by
  have h28 := h628 p P M x z T hf hcov
  have hO : rankThreePrimeCore 2 (smallRankD p x) ≠ ⊥ := by
    intro hbot
    apply hf.point.not_centralizer_le
    refine hcov.trans (sup_le inf_le_left ?_)
    have : rankThreePrimeCore 2 (rankThreePrimeCore p (centralizer ({x} : Set G))) = ⊥ := hbot
    rw [this]
    exact bot_le
  obtain ⟨f, hfp, hf2, hfD⟩ := RankFourTheoremC.PEmpty.exists_prime_pCoreOf_ne_bot hO
  have h29 := h629 p P M x z T hf hcov h28 f hfp hf2 hfD
  have h30 := h630 p P M x z T hf hcov h28 f hfp hf2 hfD h29
  have h31 := h631 p P M x z T hf hcov h28 f hfp hf2 hfD h29 h30
  obtain ⟨a, haF, ha1, J, hJ, hJ3, hFJ⟩ := h31
  obtain ⟨⟨E, -, hEp, -, -, hEc, -, hEi⟩, hN⟩ := h30
  exact false_of_closing_paragraph hK hfp hf2 h29.2.2.2.1 h29.2.2.2.2.1 hEp hEi hEc hN haF ha1
    (main62x_isKGroup_centralizer hS ha1) hJ hJ3 hFJ

theorem prop627W_of_residues (hS : Setting G) (hU0 : FullCoreLocal G)
    (hK : KFactAbelianSylowRankThree) (h622 : GL83SmallRankProp622 G)
    (h628 : GL83SmallRankLemma628 G) (h629 : GL83SmallRankLemma629 G)
    (h630 : GL83SmallRankLemma630 G) (h631 : GL83SmallRankLemma631 G) :
    GL83SmallRankProp627W G := by
  intro p P M hs
  have hprime : p.Prime := sigmaA_prime p hs.mem_sigmaA
  have key : ∀ x : G, SmallRankPoint P M x → ∀ T : Subgroup G, SmallRankSylowTwo P M T →
      p = 3 ∧ (SmallRankCaseOne x T ∨ SmallRankCaseTwoW M x T) := by
    intro x hx T hT
    by_contra hfail
    have : Fact p.Prime := ⟨hprime⟩
    have hPne : (P : Subgroup G) ≠ ⊥ := fun h0 => hx.ne_one (by simpa [h0] using hx.mem)
    obtain ⟨z, hz⟩ := main62x_exists_central hPne
    have hf : Prop627Failure G p P M x z T := ⟨hs, hx, hz, hT, hfail⟩
    rcases h622 p P M hs x hx T hT with hcov | ⟨rfl, h1⟩
    · exact main62x_false hS hK h628 h629 h630 h631 hf hcov
    · exact hfail ⟨rfl, Or.inl h1⟩
  obtain ⟨x₀, hx₀⟩ := exists_smallRankPoint hS hU0 hs.mem_sigmaA hs.isCoreMaxLocal
    hs.not_gamma_one_le hs.largeObstruction_empty
  obtain ⟨T₀, hT₀⟩ := exists_smallRankSylowTwo hS hs.mem_sigmaA hs.isCoreMaxLocal
  exact ⟨(key x₀ hx₀ T₀ hT₀).1, fun x hx T hT => (key x hx T hT).2⟩

end CFSG.LocalAnalysis.RankThreeTheoremC
