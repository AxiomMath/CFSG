module

public import CFSG.RankThree.PartTwo.Sec15.Sylow155R3K9Core
public import Certificates.Certificate2244
public import Certificates.Certificate2245
public import Certificates.Certificate8057
public import Certificates.Certificate9125
import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.ThetaSpor.HeThree
import CFSG.Quasithin.Background.A318POutHe
import CFSG.RankThree.PartTwo.KFacts.K426RestMcL
import CFSG.RankThree.PartTwo.Sec15.Sylow155R3K9CritJ2
import CFSG.RankThree.PartTwo.Sec4.Item47Native
import CFSG.RankThree.PartTwo.Sec4.RonanK429RowHComp
import CFSG.Sporadic.Bridge.HeSurj
import CFSG.Sporadic.HeldB.CertPBridge
import CFSG.Sporadic.Presentation.McLExact
import CFSG.Sporadic.Schreier.MathieuOddCoreClasses
public import CFSG.Assembly.OrderReductions.InvertedSubgroup
public import CFSG.Assembly.OrderReductions.OddInversion
public import CFSG.Certificates.CosetTableCompactPresented
public import CFSG.Certificates.WordSubgroupRel
public import CFSG.ClassicalGroups.Symplectic.Simple
public import CFSG.GroupTheory.HallHigmanPiCore
public import CFSG.LieType.Chevalley.LangRootArithmetic
public import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueKProper
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueKProperGroups
public import CFSG.LocalAnalysis.ComponentInitial.LinearInvolutionFixedField
public import CFSG.LocalAnalysis.ComponentInitial.SuzukiModelSchreier
public import CFSG.LocalAnalysis.RankThreeEvenClassification.ComponentCore
public import CFSG.LocalAnalysis.ShultStronglyClosedTI.SuzukiModelPointStructure
public import CFSG.RankThree.PartTwo.Sec12.Notation
public import CFSG.RankThree.PartTwo.Sec4.Item47Bridges
public import CFSG.RankThree.PartTwo.Sec4.Item47Diag
public import CFSG.RankThree.PartTwo.Sec4.Item47LThree
public import CFSG.RankThree.PartTwo.Sec4.Item47SpFour
public import CFSG.RankThree.PartTwo.Sec4.Item47Statement
public import CFSG.RankThree.PartTwo.Sec4.LThreePiItem411
public import CFSG.RankThree.PartTwo.Sec4.ProjSLEquiv
public import CFSG.RankThree.PartTwo.Sec8.Statements
public import CFSG.Sporadic.Bridge.McLSurj
public import CFSG.Sporadic.He
public import CFSG.Sporadic.Presentation.McLExactInputs
public import CFSG.StronglyEmbedded.ParityCriterion
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
import CFSG.GH74.GLS.Balance.SolvAPIDefs
import CFSG.Mathlib.LinearAlgebra.BilinForm.Determinant
import CFSG.Open.SplitBNPair
import CFSG.Quasithin.Vol2.Ch10StatementsE
import CFSG.Quasithin.Vol2.Ch10StatementsInputs
import CFSG.Quasithin.Vol2.Ch10StatementsInputsAS
import CFSG.Quasithin.Vol2.Ch10StatementsInputsAS2
import CFSG.Quasithin.Vol2.Ch10StatementsInputsAS3
import CFSG.RankThree.PartTwo.Sec11.Inverter1118ProofSteps
import CFSG.RankThree.PartTwo.Sec11.Item1121Proof
import CFSG.RankThree.PartTwo.Sec11.Item119K
import CFSG.RankThree.PartTwo.Sec14.Item142ResProofPGL
import CFSG.RankThree.PartTwo.Sec20.OneSteps
import CFSG.RankThree.PartTwo.Sec21.Item211ProofListOf
import CFSG.RankThree.PartTwo.Sec4.Item41NarrowGriess
import Certificates.Certificate8166
public import CFSG.Sporadic.HeldB.CertPBridgeCheckInputs
public import CFSG.GroupTheory.Fitting.CharacteristicP
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.ThetaSpor.HeThreeInputs
public meta import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.ThetaSpor.HeThreeInputs
public import CFSG.LocalAnalysis.ComponentClassification.DisjointSolvableKernels
public import CFSG.LocalAnalysis.ComponentClassification.LayerMultiplication
public import CFSG.LocalAnalysis.ComponentClassification.MinimalBCenter
public import CFSG.LocalAnalysis.ComponentClassification.OrdinaryComponentJoins
public import CFSG.LocalAnalysis.ComponentClassification.TwoLayer
public import CFSG.LocalAnalysis.ComponentClassification.UniversalOrbitBlock
public import CFSG.Sporadic.HeldB.OuterArithCheck
public meta import CFSG.Sporadic.HeldB.OuterArithCheck
public import CFSG.Sporadic.Schreier.PairMcLPairs
public import CFSG.Sporadic.SmallOddCore.AutCount
public import CFSG.Sporadic.SmallOddCore.CountSplit
public import CFSG.Sporadic.SmallOddCore.McL
public import CFSG.Sporadic.SmallOddCore.McLWords
public meta import CFSG.Sporadic.SmallOddCore.McLWords
public import CFSG.Sporadic.Schreier.PairHeCheck
public meta import CFSG.Sporadic.Schreier.PairHeCheck

public section

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R3

open CFSG.RankThree.PartTwo.Sec4 (Spor)
open CFSG.RankThree.PartTwo.Sec4.RonanK429H (not_three_dvd_outer_of_le_two
  not_three_dvd_outer_of_mulEquiv)

theorem rowOfK9_mcl :
    RowOfK9 (Spor .McL) := by
  refine rowOfK9_spor CFSG.Sporadic.Bridge.McL.nonempty_mulEquiv ?_
  intro S _ _ _ hna ⟨e⟩
  have : Finite (Blueprint.NativeSporadic.Carrier .McL) := Finite.of_equiv S e.toEquiv
  refine noCfgJ2_of_model (G' := Blueprint.NativeSporadic.McL) e
    (center_eq_bot_of_nonabelian hna)
    (not_three_dvd_outer_of_mulEquiv e (not_three_dvd_outer_of_le_two Sec4.card_outer_McL))
    fun y hy => goodJ2_of_not_dvd_twentyFive ?_
  rcases KFacts.K426Rest.mclThreeCentralizerCard y hy with h | h <;> rw [h] <;> norm_num

theorem rowOfK9_he :
    RowOfK9 (Spor .He) := by
  refine rowOfK9_spor CFSG.Sporadic.Bridge.He.nonempty_mulEquiv ?_
  intro S _ _ _ hna ⟨e⟩
  refine noCfgJ2_of_subgroupModel (e.trans CFSG.Sporadic.HeldB.heEquivP)
    (center_eq_bot_of_nonabelian hna)
    (CFSG.Quasithin.A318P.not_dvd_outer_He e Nat.prime_three (by norm_num)) fun x hx hx3 =>
      goodJ2_of_not_dvd_twentyFive ?_
  have hcard : Nat.card ↥(CFSG.Sporadic.Schreier.centralizerIn CFSG.Sporadic.HeldB.heP x) = 7560 ∨
      Nat.card ↥(CFSG.Sporadic.Schreier.centralizerIn CFSG.Sporadic.HeldB.heP x) = 504 := by
    rcases CFSG.AGLEmbeddingD2.Wilson.ThetaSpor.He.three_conj_cases hx hx3 with
      ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · left
      rw [CFSG.Sporadic.Schreier.centralizerIn_conj _ hc,
        Subgroup.card_map_of_injective (MulAut.conj c).injective]
      exact CFSG.AGLEmbeddingD2.Wilson.ThetaSpor.He.card_cent_A
    · right
      rw [CFSG.Sporadic.Schreier.centralizerIn_conj _ hc,
        Subgroup.card_map_of_injective (MulAut.conj c).injective]
      exact CFSG.AGLEmbeddingD2.Wilson.ThetaSpor.He.card_cent_B
  rw [inf_comm]
  rcases hcard with h | h <;> (change ¬ 25 ∣ Nat.card ↥(CFSG.Sporadic.Schreier.centralizerIn
    CFSG.Sporadic.HeldB.heP x); rw [h]; norm_num)

end CFSG.RankThree.PartTwo.Sec15.Sylow155R3
