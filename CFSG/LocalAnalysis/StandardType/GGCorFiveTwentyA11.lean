module

public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentyDichotomy
public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentyExcRefl
public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentyNbrQTwoQFour
public import CFSG.LocalAnalysis.StandardType.GGSecFiveNonWeylKnownDefs
import CFSG.Shared.LocalAnalysis.StandardType.GGCorFiveTwentyDichotomy

public section

namespace CFSG.StandardType

@[expose] def GGSecFiveA11ConfigWide {G : Type} [Group G] [Finite G] (p : ℕ) (B _Bs : Subgroup G)
    (x : G) (L D J : Subgroup G) : Prop :=
  p = 7 ∧ Open.StatedClassicalModel (L ⧸ Subgroup.center L) .PSL 4 2 3 ∧
    ∃ (y : G) (K : Subgroup G), GGNbr p B x D J y K ∧
      Open.StatedClassicalModel (K ⧸ Subgroup.center K) .PSL 9 2 1

theorem GGSecFiveA11Config.toWide {G : Type} [Group G] [Finite G] {p : ℕ} {B Bs : Subgroup G}
    {x : G} {L D J : Subgroup G} (h : GGSecFiveA11Config p B Bs x L D J) :
    GGSecFiveA11ConfigWide p B Bs x L D J := by
  obtain ⟨hp, hL, y, K, hnb, hK, -⟩ := h
  exact ⟨hp, hL, y, K, hnb, hK⟩

@[expose] def GGCorFiveTwentyInputNbrQTwoQFourNoA11Cfg : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G),
    GGCorFiveTwentyHyp p B Bs x L D J → GGInnerDiagOnLabel GGLabQFour p Bs L →
      ¬ GGNbrLabelsOk p B Bs x D J → ¬ GGSecFiveA11Config p B Bs x L D J →
        Subgroup.normalizer (Bs : Set G) ≤ Subgroup.normalizer (ggG0 p B x L D J : Set G)

@[expose] def GGCorFiveTwentyA11CfgInput : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G),
    GGCorFiveTwentyHyp p B Bs x L D J → GGInnerDiagOnLabel GGLabQFour p Bs L →
      GGSecFiveA11ConfigWide p B Bs x L D J →
        Subgroup.normalizer (Bs : Set G) ≤ Subgroup.normalizer (ggG0 p B x L D J : Set G)

@[expose] def GGCorFiveTwentyA11CfgTBInput : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G),
    GGCorFiveTwentyHyp p B Bs x L D J → GGInnerDiagOnLabel GGLabQFour p Bs L →
      GGSecFiveA11ConfigWide p B Bs x L D J →
        ∀ [Fact p.Prime], Nonempty (GGExcReflTBData p Bs L J)

@[expose] def GGCorFiveTwentyA11CfgRootGenLInput : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G),
    GGCorFiveTwentyHyp p B Bs x L D J → GGInnerDiagOnLabel GGLabQFour p Bs L →
      GGSecFiveA11ConfigWide p B Bs x L D J → GGRootCompGenAvoiding p Bs L

@[expose] def GGCorFiveTwentyA11CfgRootGenNbrInput : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G),
    GGCorFiveTwentyHyp p B Bs x L D J → GGInnerDiagOnLabel GGLabQFour p Bs L →
      GGSecFiveA11ConfigWide p B Bs x L D J →
        ∀ (y : G) (K : Subgroup G), GGNbr p B x D J y K → GGRootCompGenAvoiding p Bs K

theorem GGCorFiveTwentyInputNbrQTwoQFour.noA11Cfg (h : GGCorFiveTwentyInputNbrQTwoQFour) :
    GGCorFiveTwentyInputNbrQTwoQFourNoA11Cfg :=
  fun G _ _ p B Bs x L D J hH hq hN _ => h G p B Bs x L D J hH hq hN

theorem ggCorFiveTwentyA11CfgInput_of_rootGen (hL : GGLBalanceInput) (hP : GGStdSubPrimeInput)
    (hTB : GGCorFiveTwentyA11CfgTBInput) (hLg : GGCorFiveTwentyA11CfgRootGenLInput)
    (hKg : GGCorFiveTwentyA11CfgRootGenNbrInput) : GGCorFiveTwentyA11CfgInput := by
  intro G _ _ p B Bs x L D J hHyp hq hA
  have : Fact p.Prime := ⟨hHyp.1.1.2.2.2.2.2.1.1⟩
  obtain ⟨T⟩ := hTB G p B Bs x L D J hHyp hq hA
  exact normalizer_of_tb_rootGen_qFour hL hP hHyp T (hLg G p B Bs x L D J hHyp hq hA)
    (hKg G p B Bs x L D J hHyp hq hA)

theorem GGCorFiveTwentyInputNbrQTwoQFour.of_a11Cfg (hA : GGCorFiveTwentyA11CfgInput)
    (hR : GGCorFiveTwentyInputNbrQTwoQFourNoA11Cfg) : GGCorFiveTwentyInputNbrQTwoQFour := by
  intro G _ _ p B Bs x L D J hH hq hN
  by_cases hD : GGSecFiveA11Config p B Bs x L D J
  · exact hA G p B Bs x L D J hH hq hD.toWide
  · exact hR G p B Bs x L D J hH hq hN hD

end CFSG.StandardType
