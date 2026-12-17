module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KAdj.StatementB
public import CFSG.Quasithin.Background.B4Models
public import CFSG.Open.StatedDefs

import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KAdj.SL
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KAdj.SLFlagMat
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KAdj.SLParabolic
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KAdj.LineTransport
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KAdj.Adjust
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KTab23d.FixedLineSL
import CFSG.LocalAnalysis.UniquenessCase.UC22P22d
public import CFSG.CGT.Timmesfeld75.L2Pair
public import CFSG.CGT.Timmesfeld75.ListWCBasic
public import CFSG.CharacterTheory.CyclicBlocks.Family
public import CFSG.CharacterTheory.Semidihedral.Principal.LargePrimeTorusSylowCentralizers
public import CFSG.CharacterTheory.Semidihedral.Principal.PrimeTorusBlockAlignment
public import CFSG.CharacterTheory.Wreathed.FourPointInvolutionHexagon
public import CFSG.CharacterTheory.Wreathed.OrderThirtyTwoWreathFusion
public import CFSG.ClassicalInvolution.Models.SymplecticPairs.ShortRoot
public import CFSG.Combinatorics.AperiodicCentralInvolution
public import CFSG.Combinatorics.AperiodicFiveOfSix
public import CFSG.Combinatorics.AperiodicOppositeComponents
public import CFSG.Combinatorics.AperiodicSixteenGraphDistances
public import CFSG.Combinatorics.OuterLayerPredecessors
public import CFSG.GH74.BNPair.Defs
public import CFSG.GH74.GLS.IVK.L2.F1
public import CFSG.GH74.KGroups.L3EpsNoNormalThree
public import CFSG.GH74.KGroups.L3EpsOutExp
public import CFSG.GH74.KGroups.L3EpsOuterLin
public import CFSG.LieType.SeitzGeneration.NonabHeisThreeCore
public import CFSG.LieType.SeitzGeneration.NonabHeisThreeUnitary
public import CFSG.LieType.SeitzGeneration.UnitaryBlocks
public import CFSG.LieType.SeitzGeneration.UnitaryHyperScope
public import CFSG.LinearAlgebra.LinearGroups.UnitaryThreeOverNine
public import CFSG.LinearAlgebra.LinearGroups.UnitaryThreeOverNineInvolutions
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalSixStructure
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogG2EvenCanonicalField
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogSpExclusion
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogSpSuzukiCentralizer
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogSpWedge
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X7bPairs
public import CFSG.LocalAnalysis.SectionRank.QTK.CentreFact.Bounded
public import CFSG.LocalAnalysis.SectionRank.QTK.EvenOrth
public import CFSG.LocalAnalysis.SectionRank.QTK.Exc
public import CFSG.LocalAnalysis.SectionRank.QTK.OddOrth
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.StatementsRootModule
public import CFSG.LocalAnalysis.UniquenessCase.UC22S20b
public import CFSG.Mathlib.LinearAlgebra.BilinForm.Determinant
public import CFSG.Quasithin.EmptyFaithful.Setting
public import CFSG.RankThree.CentralLiftSO.SplitTorusWeyl
public import CFSG.RankThree.OddKernel.CompleteRankComparison
public import CFSG.RankThree.PartOne.KF.ClsPSL
public import CFSG.RankThree.PartOne.KF.SU5Model
public import CFSG.RankThree.PartOne.KF.SymCtxMatrix
public import CFSG.RankThree.PartOne.KF.ToralQuot
public import CFSG.RankThree.PartOne.KF.UnitaryModel
public import CFSG.RankThree.PartOne.S11c.Sec66PSL
public import CFSG.RankThree.PartOne.S11c.Sec66Sp
public import CFSG.RankThree.PartOne.S11c.SuFiveD
public import CFSG.RankThree.PartOne.S11d.OutSymplectic
public import CFSG.RankThree.PartOne.S11d.OutUnitary
public import CFSG.RankThree.PartOne.S9.Sylow.ExclusionBasic
public import CFSG.Sporadic.Recognition.JankoWongPSLNine
public import CFSG.Sporadic.Schreier.J4SProfileNode
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2NormalizedRootSylowCount
import CFSG.LieType.CurtisTits.SpecialLinear
import CFSG.LocalAnalysis.UniquenessCase.UC22Bridge
public import CFSG.ClassicalGroups.SpecialLinear.InvolutionTransvectionClass
public import CFSG.ClassicalGroups.SpecialLinear.TransvectionConjugacy

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE

open CFSG.Open CFSG.Quasithin CFSG.LocalAnalysis.UniquenessCase.PartTwo

theorem kAdjAt_of_realizes_sl {W : Type} [CommGroup W] [Finite W] (H : Subgroup (MulAut W))
    {k : ℕ} (hk : 3 ≤ k) {K : Type} [Field K] [Finite K] [CharP K 2] {n : ℕ}
    (hK : Nat.card K = 2 ^ n) (hn : 2 ≤ n)
    (hreal : (FFModel.nat (StatedSL k K)).Realizes H ⊤ ⊥) : KAdjAt W H n := by
  have : NeZero k := ⟨by omega⟩
  refine kAdjAt_of_model H n n (Or.inl rfl) (slU k K) (slQAlpha k K) (slQZero k K) ?_
    (isParabolicTwo_slQAlpha (by omega)) (slU_le_slQAlpha k K) (not_slQAlpha_le_slQZero (by omega))
    (fun P hP hU hnot => slQAlpha_le_of_parabolic (by omega) hP hU hnot)
    (fun r hr hr2 _ t ht hord => kAdj_model_sl hk hK hn (hr.odd_of_ne_two hr2) ht hord)
  intro S
  obtain ⟨U, hU⟩ := exists_sylow_slU (k := k) (K := K) (by omega)
  obtain ⟨φ, h1, h2⟩ := exists_mulEquiv_pointStab_eq_map_sylow hreal
    (KTabD.sylowFixedLine_statedSL (K := K) (d := k) (by omega)) U (hU ▸ slU_le_slQZero) S
  exact ⟨φ, hU ▸ h1, h2⟩

theorem kAdjAt_sl {W : Type} [CommGroup W] [Finite W] (H : Subgroup (MulAut W)) {n k : ℕ}
    (hk : k = 3 ∨ k = 4) (h : IsSLn ↥H k n ∧ CFSG.Quasithin.BinaryNaturalSL H ⊤ ⊥ k n)
    (hn : 3 ≤ n) : KAdjAt W H n := by
  obtain ⟨K, hKf, hKfin, hKcard, hreal⟩ := h.2
  let : Field K := hKf
  let : Finite K := hKfin
  have : CharP K 2 := ASVolI.burnsideB49_charP_two (by omega) hKcard
  exact kAdjAt_of_realizes_sl H (by omega) hKcard (by omega) hreal

end CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE
