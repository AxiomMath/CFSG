module

public import CFSG.Certificates.Kernel.Spor.RawSound
public import CFSG.Certificates.Kernel.Misc.HexFlatSound
public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicMcLW
public meta import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicMcLW
public meta import Certificates.Kernel.Sporadic.RawGen
import Certificates.Kernel.Misc.Perm.HexCmd
import CFSG.Certificates.Kernel.Common.Harness
public meta import CFSG.LocalAnalysis.ComponentClassification.DisjointSolvableKernels
public import CFSG.LocalAnalysis.ComponentClassification.DisjointSolvableKernels
public import CFSG.LocalAnalysis.ComponentClassification.GeneralizedFitting
public meta import CFSG.LocalAnalysis.ComponentClassification.GeneralizedFitting
public import CFSG.LocalAnalysis.ComponentClassification.LayerMultiplication
public meta import CFSG.LocalAnalysis.ComponentClassification.LayerMultiplication
public import CFSG.LocalAnalysis.ComponentClassification.MinimalBCenter
public meta import CFSG.LocalAnalysis.ComponentClassification.MinimalBCenter
public meta import CFSG.LocalAnalysis.ComponentClassification.OrdinaryComponentJoins
public import CFSG.LocalAnalysis.ComponentClassification.OrdinaryComponentJoins
public meta import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicGenCensus
public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicGenCensus
public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicPairCensus
public meta import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicPairCensus
public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicPairCensusW
public meta import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicPairCensusW
public import CFSG.LocalAnalysis.ComponentClassification.TwoLayer
public meta import CFSG.LocalAnalysis.ComponentClassification.TwoLayer
public import CFSG.LocalAnalysis.ComponentClassification.UniversalOrbitBlock
public meta import CFSG.LocalAnalysis.ComponentClassification.UniversalOrbitBlock
public meta import CFSG.Monster.Code.Weights
public import CFSG.Monster.Code.Weights
public import CFSG.RankThree.Native.HSMcLSmallCheck
public meta import CFSG.RankThree.Native.HSMcLSmallCheck

public section

namespace CertificateChecks.KernelCensus.McLK

@[expose] def mclDW : List (List Int) := CFSG.Sporadic.Schreier.mclWords.toList.drop 2

end CertificateChecks.KernelCensus.McLK

end

set_option maxRecDepth 400000

#ks_chars CertificateChecks.KernelCensus.McLS CFSG.Sporadic.Schreier.mclStrongHex
#kmisc_hexflat CertificateChecks.KernelCensus.McLS CFSG.Sporadic.Schreier.mclStrongHex 4 275 9 13

#ks_rawchain CertificateChecks.KernelCensus.McLC 275 9 55
  CFSG.Sporadic.Schreier.mclStrongArrs
  CFSG.Sporadic.Schreier.PairMcL.baseArr 2
  CertificateChecks.KernelCensus.McLK.mclDW

namespace CertificateChecks.KernelThFamC.K19766
open CFSG.KC.Misc.HexFlat
open CFSG.KS.Raw

public theorem strong_eq (j : Nat) (hj : j < 13) :
    CFSG.Sporadic.Schreier.mclStrongArrs[j]! =
      unpack 275 9 (CertificateChecks.KernelCensus.McLS.F j) := by
  have h := hexTable_sound CertificateChecks.KernelCensus.McLS.all j hj
  rw [← CertificateChecks.KernelCensus.McLS.eq] at h
  rw [← h, CFSG.Sporadic.Schreier.mclStrongArrs, getElem!_pos _ _ (by simp; omega),
    Array.getElem_ofFn]

end CertificateChecks.KernelThFamC.K19766

namespace CertificateChecks.KernelCensus.McLK
open CFSG.KC.Enum
open CFSG.KS
set_option maxRecDepth 1000000

public theorem hperm : allN 13 (fun j => permOK 275 9 (mask 9) (275 * 9) (McLC.S j) (McLC.SI j)) =
    true := by
  quickRfl

end CertificateChecks.KernelCensus.McLK
