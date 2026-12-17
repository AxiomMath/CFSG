module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.Y10GTriFix
import CFSG.LocalAnalysis.ComponentClassification.ExcSelectorEvenG2Two
import CFSG.RankThree.PartTwo.Sec8.Item812Res8ProofGammaInner
import CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2.TriD4OuterAux.Two
import CFSG.Certificates.LiftedSchreierData
import CFSG.HardMathSupport.Timmesfeld.CrossChar.TrialityA2TwoHolds
import CFSG.Monster.AxisCount.HSIdentBaby
import CFSG.Monster.AxisCount.HSIdentSmall
import CFSG.RankThree.Asc83Table.PermTables
import CFSG.RankThree.PartTwo.Sec13.Item135
import CFSG.RankThree.PartTwo.Sec14.Item1411HJ
import CFSG.RankThree.PartTwo.Sec14.Item143N
import CFSG.RankThree.PartTwo.Sec15.Item157
import CFSG.RankThree.PartTwo.Sec16.Item1617StepsProofFus
import CFSG.RankThree.PartTwo.Sec16.Item1617StepsProofTools
import CFSG.RankThree.PartTwo.Sec16.Item167Proof
import CFSG.RankThree.PartTwo.Sec16.Item16Tail17
import CFSG.RankThree.PartTwo.Sec16.Item16Tail19
import CFSG.RankThree.PartTwo.Sec16.Item16TailMore
import CFSG.RankThree.PartTwo.Sec17.Item1724Two
import CFSG.RankThree.PartTwo.Sec17.Item17TailSteps
import CFSG.RankThree.PartTwo.Sec17.RouteProvers
import CFSG.RankThree.PartTwo.Sec17.RouteProvers142
import CFSG.RankThree.PartTwo.Sec21.Item226Steps
import CFSG.RankThree.PartTwo.Sec21.Item229
import CFSG.RankThree.PartTwo.Toolkit.M12Local
import CFSG.RankThree.S4Free.SuzukiEight
import CFSG.Sporadic.Bridge.Catalogue
import CFSG.Sporadic.Presentation.McLExactInputs
import Certificates.Certificate10027
import Certificates.Certificate14953
import Certificates.Certificate16018
import Certificates.Certificate16041
import Certificates.Certificate2051
import Certificates.Certificate2057
import Certificates.Certificate2058
import Certificates.Certificate2130
import Certificates.Certificate2135
import Certificates.Certificate2145
import Certificates.Certificate2234
import Certificates.Certificate2293
import Certificates.Certificate2323
import Certificates.Certificate5133
import Certificates.Certificate6006
import Certificates.Certificate8166
import Certificates.Certificate9124
import CFSG.Sporadic.SuzOddCore.GammaStab
import CFSG.Sporadic.SuzOddCore.RelabelCheckInputs
import CFSG.YGroups.Y443.Native.BrayWords
import Certificates.Kernel.MonsterB.Bridge3114
import CFSG.Sporadic.Co2Schreier.KerCheckInputs
import CFSG.Sporadic.Co2Schreier.QCheckInputs
import CFSG.Sporadic.Schreier.Co1GenCheckInputs
import CFSG.Sporadic.Schreier.Co1LiftCheckInputs
import CFSG.Sporadic.Schreier.Co1LocalOrbitInputs
import CFSG.Sporadic.Schreier.MathieuSylowAutM12Derivs
import CFSG.Sporadic.Schreier.MathieuSylowAutM12Inputs
meta import CFSG.Sporadic.Schreier.PairJ2Cert
import CFSG.Sporadic.Schreier.PairJ2FaithfulInputs
import CFSG.Sporadic.Schreier.PairMcLTotal2Inputs
import CFSG.Sporadic.SuzOddCore.OuterCheckInputs
import CFSG.Sporadic.SuzOddCore.ThreeLocalCheckInputs
import CFSG.YGroups.Y443.Native.OrderRelInputs
import CFSG.YGroups.Y443.Native.PairRelAInputs
import CFSG.YGroups.Y443.Native.PairRelBInputs
import CFSG.YGroups.Y443.Native.PairRelCInputs
import CFSG.YGroups.Y443.Native.PairRelDInputs
meta import Certificates.Certificate2097
meta import Certificates.Certificate2145
import Certificates.Kernel.SporSch.HN.Pt2108
meta import Certificates.Kernel.SporSch.HN.Pt2108

public section

namespace CFSG.LocalAnalysis.GLTheoremA.K144

open CFSG.Open CFSG.Assembly CFSG.StandardType CFSG.LocalAnalysis.GLTheoremA
  CFSG.LocalAnalysis.GLTheoremA.Y10F CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.RankThree.PartTwo CFSG.PGLModel CFSG.HardMathSupport.Solomon.Coordinator
  CFSG.HardMathSupport.Solomon.Coordinator.LieComp

section TriFixCard


theorem card_fix_le_triFix {K₃ : Type} [Field K₃] [Finite K₃]
    (hK₃ : Nat.card K₃ = (2 ^ 1) ^ 3) (Fr : K₃ ≃+* K₃) (hFr : ∀ c, Fr c = c ^ (2 ^ 1))
    (φ : MulAut ↥(graphFixedRootGroup TwistTag.D4 K₃ Fr.toRingHom)) (hφ3 : φ ^ 3 = 1)
    (hφ : φ ∉ (MulAut.conj : ↥(graphFixedRootGroup TwistTag.D4 K₃ Fr.toRingHom) →*
      MulAut ↥(graphFixedRootGroup TwistTag.D4 K₃ Fr.toRingHom)).range) :
    Nat.card ↥(fixSubgroup φ) ≤ 12096 := by
  rcases Y10GTri.triFixModel (le_refl 1) hK₃ Fr hFr φ hφ3 hφ with
    ⟨F₀, hF₀field, hF₀fin, hF₀card, ⟨e⟩⟩ | ⟨F, hFfield, π, hF, ⟨e⟩⟩
  · let := hF₀field
    let := hF₀fin
    calc Nat.card ↥(fixSubgroup φ) = Nat.card ↥(adjointGroup Tag.G2 F₀) :=
          Nat.card_congr e.toEquiv
      _ = 12096 :=
          CFSG.ComponentClassification.ExcSelector.card_adjointGroup_G2_two
            (by simpa using hF₀card)
      _ ≤ 12096 := le_rfl
  · let := hFfield
    let := hF.finite
    calc Nat.card ↥(fixSubgroup φ) =
          Nat.card ↥(CFSG.PGLModel.projImage (Sec4.glPi π 3 (2 ^ 1) F)) :=
          Nat.card_congr e.toEquiv
      _ = (2 ^ 1) ^ 3 * ((2 ^ 1) ^ 2 - 1) *
            cond π ((2 ^ 1) ^ 3 - 1) ((2 ^ 1) ^ 3 + 1) :=
          CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.card_projImage_glPi_three hF
      _ ≤ 12096 := by cases π <;> norm_num [cond]

end TriFixCard

end CFSG.LocalAnalysis.GLTheoremA.K144
