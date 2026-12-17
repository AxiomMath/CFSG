module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.L246B42J2Data
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.L246B42J2Index
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.L246B42J2Multi
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1HeSylArr
public import CFSG.Sporadic.SmallOddCore.J2Data
public import CFSG.Sporadic.Schreier.PairJ2Cert
public meta import CFSG.LocalAnalysis.QuasithinUnique.Constrained.L246B42J2Data
public meta import CFSG.LocalAnalysis.QuasithinUnique.Constrained.L246B42J2Index
public meta import CFSG.LocalAnalysis.QuasithinUnique.Constrained.L246B42J2Multi
public meta import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1HeSylArr
public meta import CFSG.Sporadic.SmallOddCore.J2Data
public meta import CFSG.Sporadic.Schreier.PairJ2Cert
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.L246B42J2CheckInputs
public meta import CFSG.LocalAnalysis.ComponentClassification.DisjointSolvableKernels
public meta import CFSG.LocalAnalysis.ComponentClassification.LayerMultiplication
public meta import CFSG.LocalAnalysis.ComponentClassification.MinimalBCenter
public meta import CFSG.LocalAnalysis.ComponentClassification.OrdinaryComponentJoins
public meta import CFSG.LocalAnalysis.ComponentClassification.TwoLayer
public meta import CFSG.LocalAnalysis.ComponentClassification.UniversalOrbitBlock
public meta import CFSG.LocalAnalysis.SectionRank.SQT
import Certificates.Kernel.LocalQT.SV.C4127
public import CFSG.Foundations.Catalog
public meta import CFSG.Foundations.Catalog
public import CFSG.LocalAnalysis.ComponentClassification.DisjointSolvableKernels
public import CFSG.LocalAnalysis.ComponentClassification.LayerMultiplication
public import CFSG.LocalAnalysis.ComponentClassification.MinimalBCenter
public import CFSG.LocalAnalysis.ComponentClassification.OrdinaryComponentJoins
public import CFSG.LocalAnalysis.ComponentClassification.TwoLayer
public import CFSG.LocalAnalysis.ComponentClassification.UniversalOrbitBlock
public import CFSG.LocalAnalysis.SectionRank.SQT

public section

namespace CFSG.QuasithinUnique.Bridge.J2Excl

open CFSG.QuasithinUnique.Setup.X1 CFSG.Sporadic.SmallOddCore CFSG.Sporadic.SmallOddCore.Native
  CFSG.Sporadic.Schreier CFSG.Sporadic.Schreier.PairNative CFSG.Monster.B.Co2
  CFSG.Monster.B.Co2.Native

theorem j2_syl_check :
    sylVerify 315 256 j2SylGens j2Par j2Lab j2Tab j2Al 4 = true :=
  KD.LQT.C4127.facts.2.2.2.2.1

end CFSG.QuasithinUnique.Bridge.J2Excl
