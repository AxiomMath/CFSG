module

public import Mathlib
public import CFSG.LocalAnalysis.ComponentClassification.J2CoverModelsNative
public meta import CFSG.LocalAnalysis.ComponentClassification.J2CoverModelsNative
public import CFSG.GH74.KGroups.CoverJ2TablesInputs
public meta import CFSG.GH74.KGroups.CoverJ2TablesInputs
import Certificates.Kernel.J2Cover.G5110

public section

namespace CFSG.GH74.KGroups.J2

open CFSG.ComponentClassification.J2Cover.Models

theorem uList_nodup : uList.Nodup :=
  CertificateChecks.KernelJ2Cover.facts5110.2.1

theorem uList_length : uList.length = 64 :=
  CertificateChecks.KernelJ2Cover.facts5110.2.2.1

theorem uList_inv :
    ∀ p ∈ uList, ∃ q ∈ uList, mulM p q = (0, 0) :=
  CertificateChecks.KernelJ2Cover.facts5110.2.2.2.2.2.1

theorem nElt_sq : mulM nElt nElt = (0, 0) :=
  CertificateChecks.KernelJ2Cover.facts5110.2.2.2.2.2.2.2.1

theorem nElt_ne : nElt ≠ (0, 0) :=
  CertificateChecks.KernelJ2Cover.facts5110.2.2.2.2.2.2.2.2.1

theorem nElt_central :
    ∀ p ∈ uList, mulM nElt p = mulM p nElt :=
  CertificateChecks.KernelJ2Cover.facts5110.2.2.2.2.2.2.2.2.2.1

theorem u_sq :
    ∀ p ∈ uList, mulM p p = (0, 0) ∨ mulM p p = nElt :=
  CertificateChecks.KernelJ2Cover.facts5110.2.2.2.2.2.2.2.2.2.2.1

theorem u_comm : ∀ p ∈ uList, ∀ q ∈ uList,
    mulM p q = mulM (0, 0) (mulM q p) ∨ mulM p q = mulM nElt (mulM q p) :=
  CertificateChecks.KernelJ2Cover.facts5110.2.2.2.2.2.2.2.2.2.2.2

end CFSG.GH74.KGroups.J2
