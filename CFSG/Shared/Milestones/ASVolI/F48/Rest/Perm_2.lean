module

public import Certificates.Data.Kernel.Misc.ArrEnum
public import Certificates.Kernel.U52.ChainX
import CFSG.CGT.Timmesfeld75.L2Pair
import CFSG.CGT.Timmesfeld75.ListWCBasic
import CFSG.Certificates.Kernel.Misc.ArrBind
import CFSG.CharacterTheory.Semidihedral.Local.FourQuaternionAutomorphisms
import CFSG.ClassicalGroups.SpecialLinear.InvolutionTransvectionClass
import CFSG.ClassicalGroups.SpecialLinear.TransvectionConjugacy
import CFSG.GH74.Statements
import CFSG.LieType.Simplicity.Classical
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogSpExclusion
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogSpWedge
import CFSG.LocalAnalysis.ProperTwoGeneratedCore.AschbacherCanonicalRemaining
import CFSG.LocalAnalysis.ProperTwoGeneratedCore.ExceptionalEightPlaneCentralizer
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.DoubleA3.Basic
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Lin2.In2421Cfg4
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Lin2.InPartI2
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Lin2.InS2Gen
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellMotion
import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.L2_5_19Defs
import CFSG.LocalAnalysis.ShultStronglyClosedTI.UnitaryRootAutomorphism
import CFSG.Milestones.ASVolI.F48.Rest.Eng
import CFSG.Milestones.ASVolI.F48.Rest.Perm
import CFSG.Milestones.ASVolI.F48.Small.Base
import CFSG.Milestones.ASVolI.F4Native
import CFSG.Quasithin.Background.F6Basic
import CFSG.Quasithin.Recognition.CertTwoLocalPair
import CFSG.Quasithin.Recognition.CertU33Wreath
import CFSG.Quasithin.Recognition.GoldschmidtTripleQuotient
import CFSG.Quasithin.Vol2.GoldschmidtF431G2RootRel
import CFSG.Quasithin.Vol2.GoldschmidtF431TSStd
import CFSG.Quasithin.Vol2.GoldschmidtF431TwoF4Thm
import CFSG.Quasithin.Vol2.GoldschmidtSec53FactsModF4
import CFSG.RankThree.PartOne.KC.EvenSymplecticFourRootAxisNormalizers
import CFSG.Sporadic.Schreier.J4SSylow
import Certificates.Kernel.J4Count.FixCE
import Certificates.Kernel.U52.Bind

namespace CertificateChecks.Batch7767
open CFSG.ASVolI
open CFSG.KC.Misc.ArrEnum
open CertificateChecks.KernelU52
set_option maxRecDepth 400000

public theorem bX : ∀ j < 6, arrBind (burnsideF48t_u52Gens ())[j]! 462 9 (CX.S j) = true := by
  intro j hj
  interval_cases j <;> quickRfl

end CertificateChecks.Batch7767
