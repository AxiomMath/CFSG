module

public import CFSG.LocalAnalysis.OddStandard.AltStdFaithfulSolomon
public import CFSG.LocalAnalysis.OddStandard.AltStdFaithfulAlt
public import CFSG.LocalAnalysis.OddStandard.AltStdFaithfulSL4
public import CFSG.Sporadic.Recognition.McLCentralizerCert
public import CFSG.Sporadic.Schreier.LyOuter
public import Certificates.Kernel.ThCent.Leaves
public import CFSG.Sporadic.Ly
public import CFSG.Timmesfeld.Orders.Classical
public import CFSG.Assembly.OrderReductions.InvertedSubgroup
public import CFSG.Assembly.OrderReductions.OddInversion
public import CFSG.Blueprint.OddStandardExact
public import CFSG.Blueprint.RecognitionDefs
public import CFSG.Certificates.WordSubgroupRel
public import CFSG.ClassicalInvolution.SmallCases.Sporadic.QuasiAssembly
public import CFSG.LieType.Chevalley.RootCommutatorData
public import CFSG.LieType.Multipliers.ProductKernel
public import CFSG.LieType.Multipliers.U42Bridge
public import CFSG.LieType.Multipliers.U43Action
public import CFSG.LieType.Multipliers.U43BridgeInputs
public import CFSG.LieType.Multipliers.U62Action
public import CFSG.LieType.Multipliers.U62Bridge
public import CFSG.LieType.Steinberg.Exceptional.E6E7
public import CFSG.LieType.Steinberg.Families
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueKProper
public import CFSG.LocalAnalysis.ComponentClassification.DisjointSolvableKernels
public import CFSG.LocalAnalysis.ComponentClassification.LayerMultiplication
public import CFSG.LocalAnalysis.ComponentClassification.MinimalBCenter
public import CFSG.LocalAnalysis.ComponentClassification.OrdinaryComponentJoins
public import CFSG.LocalAnalysis.ComponentClassification.StandardRecognitionQuaternion
public import CFSG.LocalAnalysis.ComponentClassification.TBLitCover
public import CFSG.LocalAnalysis.ComponentClassification.TBLitInputs
public import CFSG.LocalAnalysis.ComponentClassification.TwoLayer
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedGSBFixedLayer
public import CFSG.LocalAnalysis.ComponentClassification.UniversalOrbitBlock
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.NativeModel
public import CFSG.LocalAnalysis.EvenSmallLie.Sp6JCondition
public import CFSG.LocalAnalysis.OddStandard.ChildHe
public import CFSG.LocalAnalysis.OddStandard.GlueL34
public import CFSG.LocalAnalysis.SectionRank.ClassicalOdd
public import CFSG.LocalAnalysis.SectionRank.EvenCover.LinearStep
public import CFSG.LocalAnalysis.SectionRank.Sporadic.TitsGen
public import CFSG.LocalAnalysis.SectionRank.SporadicCover
public import CFSG.Monster.B.Classical.PlaneAut
public import CFSG.Monster.B.TwoA.Amalgam.Data
public import CFSG.Monster.B.TwoA.Sp8.Par1
public import CFSG.Monster.B.TwoA.Unitary.LinThree
public import CFSG.Sporadic.Bridge.LyData
public import CFSG.Sporadic.Bridge.TableSurj
public import CFSG.Sporadic.HN.LevelChainSpec
public import CFSG.Sporadic.Ly.ActionBase
public import CFSG.Sporadic.Ly.FaithSpec
public import CFSG.Sporadic.Ly.Simple
public import CFSG.Sporadic.Presentation.Common
public import CFSG.Sporadic.Schreier.LyFixedSet
public import CFSG.YGroups.Y322Central
public import Certificates.Certificate10005
public import Certificates.Certificate10006
public import Certificates.Certificate10007
public import Certificates.Certificate10008
public import Certificates.Certificate10009
public import Certificates.Certificate10012
public import Certificates.Certificate10018
public import Certificates.Certificate119
public import Certificates.Certificate12042
public import Certificates.Certificate122
public import Certificates.Certificate123
public import Certificates.Certificate16015
public import Certificates.Certificate16040
public import Certificates.Certificate2326
public import Certificates.Certificate3006
public import Certificates.Certificate3007
public import Certificates.Certificate3008
public import Certificates.Certificate3063
public import Certificates.Certificate3077
public import Certificates.Certificate3082
public import Certificates.Certificate3083
public import Certificates.Certificate3951
public import Certificates.Certificate8033
public import Certificates.Certificate9130
public import TauCeti.LinearAlgebra.CliffordAlgebra.Monomials
public import CFSG.LieType.Multipliers.F42Data
public import CFSG.LieType.Multipliers.G24Data
public import CFSG.LieType.Multipliers.U43Kernel
public import CFSG.LieType.Steinberg.G2.Perfect
public import CFSG.LieType.Universal.Spin.Structure.Entries
public import CFSG.LieType.Universal.Spin.Structure.Levels
public import CFSG.LieType.Universal.Spin.Structure.Spinor
public import CFSG.Permutation.AlternatingAutomorphism.JohnsonGraphAction
public import CFSG.Permutation.AlternatingAutomorphism.JohnsonGraphIso
public import CFSG.Permutation.AlternatingAutomorphism.ThreeCycle
public import CFSG.Permutation.AlternatingAutomorphism.ThreeCyclesPreserved
public import CFSG.Sporadic.McL.Simple
public import CFSG.Sporadic.Presentation.LyInputs
public import CFSG.Sporadic.Schreier.Co3FirstCheckInputs
public import CFSG.Sporadic.Schreier.Co3OrbitZCheckInputs
public import Certificates.Certificate10017
public import Certificates.Certificate2264
public meta import Certificates.Certificate2264
public meta import Certificates.Data.CFSGNative.SectionRank.TitsChain

public section

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer

open Subgroup CFSG.Open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.OddStandard

theorem not_dvd_card_Ly : ¬ 44352000 ∣ 51765179004000000 := by norm_num

theorem not_dvd_card_McL : ¬ 44352000 ∣ 898128000 := by norm_num

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer
