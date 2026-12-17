module

public import CFSG.LocalAnalysis.StandardType.GGInnerD4RAMarking
public import CFSG.LocalAnalysis.GLTheoremA.S12.CanonInnBridge
public import CFSG.LocalAnalysis.StandardType.GGTableBOutdiag
public import CFSG.CharacterTheory.Wreathed.BrauerWongTypes
public import CFSG.CharacterTheory.Wreathed.WreathCentralSquare
public import CFSG.HardMathSupport.Solomon.LocalBalance.ScpQuot
public import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Inputs
public import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7Layer
public import CFSG.LocalAnalysis.EvenBN.Common.CommutatorFixed
public import CFSG.LocalAnalysis.GLTheoremA.CatA.Y10FBase2
public import CFSG.LocalAnalysis.GLTheoremA.CatA.YS1011U64Types
public import CFSG.LocalAnalysis.GLTheoremA.S10.Inputs105
public import CFSG.LocalAnalysis.GLTheoremA.S10.InputsBeta
public import CFSG.LocalAnalysis.GLTheoremA.S10.InputsSetup
public import CFSG.LocalAnalysis.GLTheoremA.S11.Inputs119
public import CFSG.LocalAnalysis.GLTheoremA.S12.Bridge
public import CFSG.LocalAnalysis.GLTheoremA.S12.Prop123
public import CFSG.LocalAnalysis.GLTheoremA.Sec5Setup
public import CFSG.LocalAnalysis.GLTheoremB.Lemma911Proof
public import CFSG.LocalAnalysis.StandardType.GGInnerD4RegimeDefs
public import CFSG.Quasithin.Background.A3ComponentsAmbient
public import CFSG.SignalizerFunctorTheorem.Nonsolvable.SolComponent.McBride
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.GroupTheory.Solvable

public section

namespace CFSG.StandardType.GGInnerD4RAParts

open CFSG CFSG.Assembly CFSG.StandardType
open CFSG.LocalAnalysis.GLTheoremA

private lemma ltrra1_induces_quotCenter_ofBot {R : Type} [Group R]
    (hcen : Subgroup.center R = ⊥) (β : MulAut R) :
    LargeEvenInduces (CFSG.LocalAnalysis.GLTheoremA.CanonInn.quotCenterEquivOfBot hcen)
      (fun s s' => s' = β s) β := by
  intro s s' hs
  subst hs
  simp [CFSG.LocalAnalysis.GLTheoremA.CanonInn.quotCenterEquivOfBot_mk]

theorem raModelSelfMarking_holds : S2MathAs51600RAMarking.RAModelSelfMarking := by
  intro lab hlab htag Q hQ
  obtain ⟨tag, rank, n⟩ := lab
  rcases htag with hA | hA
  · subst hA
    dsimp only [CFSG.StandardType.LargeEvenRawDatum] at hQ ⊢
    obtain ⟨K, hfK, hfinK, hcard, hQK⟩ := hQ
    refine ⟨K, hfK, hfinK, hcard, hQK, ?_⟩
    rintro hR hna β hβ
    have := hR
    dsimp only [CFSG.LocalAnalysis.GLTheoremA.Y10GField.InnDiagKind,
      CFSG.Assembly.LargeEvenMarking]
    refine ⟨commutator_eq_top_of_nonabelian hna, ⟨⟨.A, rank, n⟩, hlab, ?_⟩⟩
    dsimp only [CFSG.Assembly.LargeEvenRawDatum]
    refine ⟨K, hfK, hfinK, hcard, hR, hna,
      CFSG.LocalAnalysis.GLTheoremA.CanonInn.quotCenterEquivOfBot
        (center_eq_bot_of_nonabelian hna), rfl, β, hβ, ?_⟩
    exact ltrra1_induces_quotCenter_ofBot (center_eq_bot_of_nonabelian hna) β
  · subst hA
    dsimp only [CFSG.StandardType.LargeEvenRawDatum] at hQ ⊢
    obtain ⟨K, hfK, hfinK, hcard, hQK⟩ := hQ
    refine ⟨K, hfK, hfinK, hcard, hQK, ?_⟩
    rintro hR hna β hβ
    have := hR
    dsimp only [CFSG.LocalAnalysis.GLTheoremA.Y10GField.InnDiagKind,
      CFSG.Assembly.LargeEvenMarking]
    refine ⟨commutator_eq_top_of_nonabelian hna, ⟨⟨.twA, rank, n⟩, hlab, ?_⟩⟩
    dsimp only [CFSG.Assembly.LargeEvenRawDatum]
    refine ⟨K, hfK, hfinK, hcard, hR, hna,
      CFSG.LocalAnalysis.GLTheoremA.CanonInn.quotCenterEquivOfBot
        (center_eq_bot_of_nonabelian hna), rfl, β, hβ, ?_⟩
    exact ltrra1_induces_quotCenter_ofBot (center_eq_bot_of_nonabelian hna) β

end CFSG.StandardType.GGInnerD4RAParts

end
