module

import Certificates.Kernel.SuzNine.Glue
public import CFSG.Certificates.LiftedSchreierData
public import CFSG.GH74.SmallRanks.AltM11
public import CFSG.LocalAnalysis.ComponentClassification.BlockTwoProductAction
public import CFSG.LocalAnalysis.ComponentClassification.NormalizedProductSylow
public import CFSG.LocalAnalysis.ComponentClassification.TwoActionFixedInvolution
public import CFSG.LocalAnalysis.ComponentClassification.TwoActionInvariantSylow
public import CFSG.LocalAnalysis.ProperTwoGeneratedCore.CentralInvolutionStructure
public import CFSG.LocalAnalysis.QuasithinUnique.K1.EvenClassicalFamily
public import CFSG.LocalAnalysis.QuasithinUnique.K1.EvenClassicalLinearStrong
public import CFSG.LocalAnalysis.SectionRank.QTK.Insp443.Hyp
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SporadicPermutesCover
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SporadicPermutesPackage
public import CFSG.Permutation.AlternatingAutomorphism.JohnsonGraphAction
public import CFSG.Permutation.AlternatingAutomorphism.JohnsonGraphIso
public import CFSG.Permutation.AlternatingAutomorphism.ThreeCycle
public import CFSG.Permutation.AlternatingAutomorphism.ThreeCyclesPreserved
public import CFSG.Quasithin.Background.A1cA132Action
public import CFSG.Quasithin.Background.A1cA133Three
public import CFSG.Quasithin.Background.B216Quotient
public import CFSG.Quasithin.Background.E3OffenderB
public import CFSG.Quasithin.Background.E3Uniq
public import CFSG.Quasithin.Background.E4Solv
public import CFSG.Quasithin.Background.F6Amalgams
public import CFSG.Quasithin.Background.F6SolvableQuotient
public import CFSG.Quasithin.Background.F9G2
public import CFSG.Quasithin.Background.HFF
public import CFSG.Quasithin.Background.HPairBridge
public import CFSG.Quasithin.Background.HSL3Inner
public import CFSG.Quasithin.EmptyFaithful.GoldschmidtH23P4OutBase
public import CFSG.Quasithin.EmptyFaithful.S14110
public import CFSG.Quasithin.EmptyFaithful.S143Pre
public import CFSG.Quasithin.EmptyFaithful.S153Baum
public import CFSG.Quasithin.EmptyFaithful.S153Nine
public import CFSG.Quasithin.EmptyFaithful.T1531Close2
public import CFSG.Quasithin.EmptyFaithful.T1531In66b
public import CFSG.Quasithin.EmptyFaithfulMultiple.InputB19Proof
public import CFSG.Quasithin.Vol2.Ch1Faithful
public import CFSG.Quasithin.Vol2.Ch4Sec1Lem415
public import CFSG.Quasithin.Vol2.Ch4Sec4Lem445
public import CFSG.Sporadic.Schreier.J4SCommGenBase1
public import CFSG.Sporadic.Schreier.J4SLocalNodes
public import CFSG.Sporadic.SuzOddCore.FamilyCheckInputs
public import CFSG.Sporadic.SuzOddCore.GammaStab
public import CFSG.Sporadic.SuzOddCore.InvTCheckInputs
public import CFSG.Sporadic.SuzOddCore.OuterCheckInputs
public import CFSG.Sporadic.SuzOddCore.RelabelCheckInputs
public import CFSG.Sporadic.SuzOddCore.ThreeLocalCheckInputs

public section

namespace CFSG.Sporadic.SuzOddCore

open CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719


theorem suz_index_nine_package : IndexNinePackage ↥(suzM.subgroupOf suzT) :=
  CertificateChecks.KernelSuzNine.package744109.1

theorem suz_index_three_package : IndexThreePackage ↥(suzM.subgroupOf suzT) :=
  CertificateChecks.KernelSuzNine.package744109.2

end CFSG.Sporadic.SuzOddCore

end
