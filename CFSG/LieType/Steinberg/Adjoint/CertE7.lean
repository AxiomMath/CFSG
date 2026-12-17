module

public import CFSG.LieType.Steinberg.Adjoint.CertE7Inputs
public import Certificates.Certificate119

public import CFSG.LieType.Steinberg.Adjoint.CertE7Weyl
public import CFSG.LieType.Steinberg.Adjoint.CertE7Pairs
public import CFSG.LieType.Steinberg.Adjoint.Brackets
public import CFSG.LieType.Steinberg.Adjoint.CertPinned
public import CFSG.LieType.Steinberg.Adjoint.Pairs
import Mathlib.Tactic.IntervalCases
public import Certificates.Certificate78
public import Certificates.Certificate79
public import Certificates.Certificate80
public import Certificates.Certificate81
public import Certificates.Certificate113
public import Certificates.Certificate114
public import Certificates.Certificate117
public import Certificates.Certificate120
public import Certificates.Certificate121

public section

namespace CFSG.LieType.Steinberg.Adjoint

open CFSG.Blueprint.Chevalley

theorem e7AdjData_checkWeyl : e7AdjData.checkWeyl = true := by
  rw [AdjData.checkWeyl, CertificateChecks.Batch119.e7AdjData_nR, show (126 : ℕ) = 7 * 18 from rfl]
  refine e7AdjData.checkWeylRange_of_slices 0 18 7 fun s hs => ?_
  interval_cases s
  exacts [CertificateChecks.Batch79.e7AdjData_checkWeyl_0, CertificateChecks.Batch79.e7AdjData_checkWeyl_1, CertificateChecks.Batch79.e7AdjData_checkWeyl_2,
    CertificateChecks.Batch79.e7AdjData_checkWeyl_3, CertificateChecks.Batch79.e7AdjData_checkWeyl_4, CertificateChecks.Batch79.e7AdjData_checkWeyl_5, CertificateChecks.Batch79.e7AdjData_checkWeyl_6]

theorem e7AdjData_checkPairs : e7AdjData.checkPairs = true := by
  rw [AdjData.checkPairs, CertificateChecks.Batch119.e7AdjData_nR, show (126 : ℕ) = 7 * 18 from rfl]
  refine e7AdjData.checkPairsRange_of_slices 0 18 7 fun s hs => ?_
  interval_cases s
  exacts [CertificateChecks.Batch78.e7AdjData_checkPairs_0, CertificateChecks.Batch78.e7AdjData_checkPairs_1, CertificateChecks.Batch78.e7AdjData_checkPairs_2,
    CertificateChecks.Batch78.e7AdjData_checkPairs_3, CertificateChecks.Batch78.e7AdjData_checkPairs_4, CertificateChecks.Batch78.e7AdjData_checkPairs_5,
    CertificateChecks.Batch78.e7AdjData_checkPairs_6]

theorem e7AdjData_valid : e7AdjData.Valid :=
  ⟨CertificateChecks.Batch119.e7AdjData_checkTables, CertificateChecks.Batch119.e7AdjData_checkSimple, e7AdjData_checkWeyl, e7AdjData_checkPairs,
    CertificateChecks.Batch119.e7AdjData_checkPairNorm⟩

end CFSG.LieType.Steinberg.Adjoint
