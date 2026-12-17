module

public import CFSG.GH74.GLS.Prop27.LocBal
public import CFSG.GH74.KGroups.L33
public meta import CFSG.GH74.GLS.Prop27.LocBal
public meta import CFSG.GH74.KGroups.L33
public import Certificates.Certificate5120
public meta import CFSG.Assembly.BalancedOddCoreCompletion
public import CFSG.Assembly.BalancedOddCoreCompletion
public meta import CFSG.Assembly.CompletedOddCoreElimination
public import CFSG.Assembly.CompletedOddCoreElimination
public meta import CFSG.Fischer.Uniq.CompTau
public import CFSG.Fischer.Uniq.CompTau
public import CFSG.GH74.E2.ComponentsShape
public meta import CFSG.GH74.E2.ComponentsShape
public import CFSG.GH74.GLS.Statements
public meta import CFSG.GH74.GLS.Statements
public import CFSG.LinearAlgebra.LinearGroups.CoordinateData
public meta import CFSG.LinearAlgebra.LinearGroups.CoordinateData
public meta import Certificates.Certificate5007
public import Certificates.Certificate5007
import Certificates.Kernel.PermCent.KL33Glue
public import CFSG.LocalAnalysis.SignalizerFunctor.CoprimeElementaryProjectiveRank
public meta import CFSG.LocalAnalysis.SignalizerFunctor.CoprimeElementaryProjectiveRank
public import CFSG.LocalAnalysis.SignalizerFunctor.ElementaryAutomorphismEnd
public meta import CFSG.LocalAnalysis.SignalizerFunctor.ElementaryAutomorphismEnd
public import CFSG.LocalAnalysis.SignalizerFunctor.FrattiniQuotientActions
public meta import CFSG.LocalAnalysis.SignalizerFunctor.FrattiniQuotientActions
public import CFSG.LocalAnalysis.SignalizerFunctor.LinearPrimeExtension
public meta import CFSG.LocalAnalysis.SignalizerFunctor.LinearPrimeExtension
public import CFSG.LocalAnalysis.SignalizerFunctor.LinearScalarExtension
public meta import CFSG.LocalAnalysis.SignalizerFunctor.LinearScalarExtension
public import CFSG.LocalAnalysis.SignalizerFunctor.MinimalIncomplete
public meta import CFSG.LocalAnalysis.SignalizerFunctor.MinimalIncomplete
public import CFSG.LocalAnalysis.SignalizerFunctor.PGroupFrattini
public meta import CFSG.LocalAnalysis.SignalizerFunctor.PGroupFrattini
public import CFSG.LocalAnalysis.SignalizerFunctor.RankTransport
public import CFSG.LocalAnalysis.SignalizerFunctor.SolvableConjugatePairCore
public meta import CFSG.LocalAnalysis.SignalizerFunctor.SolvableConjugatePairCore
public import CFSG.LocalAnalysis.SignalizerFunctor.SurjectiveSylowLifting
public meta import CFSG.LocalAnalysis.SignalizerFunctor.SurjectiveSylowLifting
public import CFSG.LocalAnalysis.SignalizerFunctor.TwoQuadraticEigenvectorSpan
public meta import CFSG.LocalAnalysis.SignalizerFunctor.TwoQuadraticEigenvectorSpan
public import CFSG.Walter.J1.Local
public meta import CFSG.Walter.J1.Local

public section

namespace CFSG.GH74.GLS.Prop27

open CFSG.GH74.KGroups CFSG.GH74.E2 CFSG.Certificates CFSG.Sporadic.Schreier

theorem locBal2_L33 :
    LocBal2 ShapeL33 :=
  locBal2_of_autModel ShapeL33 L33.QP.originalSubgroup L33.QA.originalSubgroup Kernel.PkCV.L33R.Glue.QP_le_QA
    (fun _ _ h => by
      obtain ⟨e⟩ := L33.equiv_of_lieModel h
      exact L33.autModel e)
    Kernel.PkCV.L33R.Glue.l33_oddCore

end CFSG.GH74.GLS.Prop27
