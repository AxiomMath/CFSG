module

public import Certificates.Data.CFSGNative.Schreier.Check
public meta import Certificates.Data.CFSGNative.Schreier.Check
import Certificates.Kernel.Sporadic.SuzInv.Final0
public import CFSG.Sporadic.SuzOddCore.InvArrays
public meta import CFSG.Sporadic.SuzOddCore.InvArrays
public import Certificates.Certificate2289
public meta import Certificates.Certificate2289
public import Certificates.Data.CFSGNative.Schreier.Refine
public meta import Certificates.Data.CFSGNative.Schreier.Refine

public section

namespace Certificates

open CertificateChecks

open CFSG CFSG.Sporadic CFSG.Sporadic.SuzOddCore CFSG.Monster.B.Co2.Native CFSG.Certificates.Native in
theorem certificate2297 : rawChainOK 1782 (invFullGenArrs 0) (invFullStrongArrs 0) (invFullBases.getD 0 []).toArray
      (invFullDerivs 0) 4 = true ∧
    (rawOrbitSizes 1782 (invFullStrongArrs 0) (invFullBases.getD 0 []).toArray).prod = 322560 ∧
    rawChainOK 1782 (invInnerGenArrs 0) (invInnerStrongArrs 0)
      (invInnerBases.getD 0 []).toArray (invInnerDerivs 0) 4 = true ∧
    (rawOrbitSizes 1782 (invInnerStrongArrs 0) (invInnerBases.getD 0 []).toArray).prod =
      161280 := KernelSpor.SuzInv.facts0

end Certificates

end

namespace CFSG.ComponentClassification.AS81.SuzB0
open CFSG.Sporadic.SuzOddCore
open scoped commutatorElement

public theorem invInnerGenArrs_one_size : (invInnerGenArrs 1).size = 10 := by
  simp [invInnerGenArrs, invInnerGenCounts]

end CFSG.ComponentClassification.AS81.SuzB0

namespace CFSG.ComponentClassification.CatFactsL4U4.SuzCS
open CFSG
open CFSG.Sporadic.SuzOddCore

public theorem invInnerGenArrs_size3 : (invInnerGenArrs 3).size = 5 := by
  simp [invInnerGenArrs, invInnerGenCounts]

end CFSG.ComponentClassification.CatFactsL4U4.SuzCS
