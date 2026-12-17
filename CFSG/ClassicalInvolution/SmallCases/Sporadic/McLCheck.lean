module

public import CFSG.ClassicalInvolution.SmallCases.Sporadic.McLData
public import Certificates.Data.CFSGNative.Co3Schreier.Orbit
public import CFSG.ClassicalInvolution.SmallCases.Sporadic.McLCheckInputs
public import Certificates.Certificate9314
public meta import CFSG.ClassicalInvolution.SmallCases.Sporadic.McLData
public meta import Certificates.Data.CFSGNative.Co3Schreier.Orbit
public meta import Certificates.Data.CFSGNative.Schreier.SetOrbit
public import Mathlib

public section

namespace CFSG.ClassicalInvolution

open CFSG.Sporadic.SmallOddCore CFSG.Sporadic.SmallOddCore.Native CFSG.Sporadic.Th.Native
  CFSG.Sporadic.Schreier.Native CFSG.Certificates.Native CFSG.Sporadic.Schreier.Co3.Native
  CFSG.ClassicalInvolution.McLData

namespace McLProof

theorem kgens_check :
    Nat.card (genOf 275 kgens) = 40320 ∧ kgens.all (permOK 275) = true ∧
      kgens.all (fun g => invOK 275 g (invT 275 g)) = true ∧
      kgens.all (fun g => commTT 275 g Ta) = true ∧ kgens.length = 2 ∧
      (tblEq 275 Ta (wordTbl 275 kgens [1, 1, 1, 1, 1, 1, 1]) = true ∧
        permOK 275 (wordTbl 275 kgens [1, 1, 1, 1, 1, 1, 1]) = true) := by
  exact Certificates.certificate9314.2.1

end McLProof

end CFSG.ClassicalInvolution
