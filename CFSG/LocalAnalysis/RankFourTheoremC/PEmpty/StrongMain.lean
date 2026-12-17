module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.Strong
public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank62xDefs
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank62xFinal
import CFSG.LocalAnalysis.RankThreeUC.TheoremDClauseCCore
import CFSG.FeitThompson.OddOrderTheorem
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueKProperGroups
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.Plane
import CFSG.Shared.FeitThompson.OddOrderTheorem_11
import CFSG.Shared.LocalAnalysis.RankFourTheoremC.PEmpty.Setting

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers Subgroup
open CFSG.LocalAnalysis.RankThreeTheoremC (SmallRankSylowTwo SmallRankCover smallRankD
  Lemma628Concl Lemma629Concl Lemma630Concl Lemma631Concl KFactAbelianSylowRankThree
  false_of_closing_paragraph)
open CFSG.Yardstones.Md8ed6d263d89 (YSPEmptyStrongOfPlaneLocals)
open scoped commutatorElement

@[expose] def StepL622 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (P : Sylow p G) (M : Subgroup G) (x z : G),
    Situation G p P M → Point P M x → Central P z → Prop614At M x z →
      ∀ T : Subgroup G, SmallRankSylowTwo P M T → SmallRankCover p M x

@[expose] def StepL628 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (P : Sylow p G) (M : Subgroup G) (x z : G),
    Situation G p P M → Point P M x → Central P z → Prop614At M x z →
      ∀ T : Subgroup G, SmallRankSylowTwo P M T → SmallRankCover p M x →
        Lemma628Concl p M x z T

@[expose] def StepL629 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (P : Sylow p G) (M : Subgroup G) (x z : G),
    Situation G p P M → Point P M x → Central P z → Prop614At M x z →
      ∀ T : Subgroup G, SmallRankSylowTwo P M T → SmallRankCover p M x →
        Lemma628Concl p M x z T → ∀ f : ℕ, f.Prime → f ≠ 2 → pCoreOf f (smallRankD p x) ≠ ⊥ →
          Lemma629Concl p M x z T f

@[expose] def StepL630 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (P : Sylow p G) (M : Subgroup G) (x z : G),
    Situation G p P M → Point P M x → Central P z → Prop614At M x z →
      ∀ T : Subgroup G, SmallRankSylowTwo P M T → SmallRankCover p M x →
        Lemma628Concl p M x z T → ∀ f : ℕ, f.Prime → f ≠ 2 → pCoreOf f (smallRankD p x) ≠ ⊥ →
          Lemma629Concl p M x z T f → Lemma630Concl p x z T f

@[expose] def StepL631 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (P : Sylow p G) (M : Subgroup G) (x z : G),
    Situation G p P M → Point P M x → Central P z → Prop614At M x z →
      ∀ T : Subgroup G, SmallRankSylowTwo P M T → SmallRankCover p M x →
        Lemma628Concl p M x z T → ∀ f : ℕ, f.Prime → f ≠ 2 → pCoreOf f (smallRankD p x) ≠ ⊥ →
          Lemma629Concl p M x z T f → Lemma630Concl p x z T f → Lemma631Concl p f x

variable {G : Type} [Group G] [Finite G] {p : ℕ} {P : Sylow p G} {M : Subgroup G} {x z : G}

theorem false_of_residues (hK : KFactAbelianSylowRankThree) (h628 : StepL628) (h629 : StepL629)
    (h630 : StepL630) (h631 : StepL631) (hS : Situation G p P M) (hx : Point P M x)
    (hz : Central P z) (h614 : Prop614At M x z) {T : Subgroup G} (hT : SmallRankSylowTwo P M T)
    (hcov : SmallRankCover p M x) : False := by
  have h28 := h628 G p P M x z hS hx hz h614 T hT hcov
  have hO : rankThreePrimeCore 2 (smallRankD p x) ≠ ⊥ := by
    intro hbot
    apply hx.not_le
    refine hcov.trans (sup_le inf_le_left ?_)
    have : rankThreePrimeCore 2 (rankThreePrimeCore p (centralizer ({x} : Set G))) = ⊥ := hbot
    rw [this]
    exact bot_le
  obtain ⟨f, hfp, hf2, hfD⟩ := exists_prime_pCoreOf_ne_bot hO
  have h29 := h629 G p P M x z hS hx hz h614 T hT hcov h28 f hfp hf2 hfD
  have h30 := h630 G p P M x z hS hx hz h614 T hT hcov h28 f hfp hf2 hfD h29
  have h31 := h631 G p P M x z hS hx hz h614 T hT hcov h28 f hfp hf2 hfD h29 h30
  obtain ⟨a, haF, ha1, J, hJ, hJ3, hFJ⟩ := h31
  obtain ⟨⟨E, -, hEp, -, -, hEc, -, hEi⟩, hN⟩ := h30
  exact false_of_closing_paragraph hK hfp hf2 h29.2.2.2.1 h29.2.2.2.2.1 hEp hEi hEc hN haF ha1
    (isKGroup_centralizer hS ha1) hJ hJ3 hFJ

theorem ysPEmptyStrongOfPlaneLocals_of_steps (hK : KFactAbelianSylowRankThree)
    (h622 : StepL622) (h628 : StepL628) (h629 : StepL629) (h630 : StepL630)
    (h631 : StepL631) : YSPEmptyStrongOfPlaneLocals := by
  intro G _ _ _ hnonab hKp hchar he hpre hD1 hD2 hFC h57 p P M hp5 hIH hloc hPM h614
  by_contra hns
  have hglob : Global G := ⟨⟨inferInstance, hnonab, hKp, hchar, he, hpre⟩, hD1, hD2, hFC, h57⟩
  have hS : Situation G p P M := ⟨hglob, hp5, hIH, hloc, hPM⟩
  obtain ⟨x, hx⟩ := exists_point hS hns
  obtain ⟨z, hz, -, -, -, hB⟩ := exists_central_generator hS hx
  have h614' : Prop614At M x z := fun H hH hBH ⟨S, hSHM, hS1, hS2, hBS⟩ =>
    h614 x hx.mem hx.order hx.not_le hx.sylow H hH (by rw [hB]; exact hBH)
      ⟨S, hSHM, hS1, hS2, by rw [hB]; exact hBS⟩
  obtain ⟨T, hT⟩ := exists_sylowTwo hS
  exact false_of_residues hK h628 h629 h630 h631 hS hx hz h614' hT
    (h622 G p P M x z hS hx hz h614' T hT)

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
