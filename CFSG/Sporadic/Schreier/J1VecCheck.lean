module

public import CFSG.Sporadic.Schreier.J1CertData
public import CFSG.LocalAnalysis.ProperTwoGeneratedCore.J1ModelTransport
public meta import CFSG.Sporadic.Schreier.J1CertData
public meta import CFSG.LocalAnalysis.ProperTwoGeneratedCore.J1ModelTransport
public import CFSG.Sporadic.Schreier.J1VecCheckInputs
import Certificates.Kernel.SporSch.J1.Vec2167

public section

namespace CFSG.Sporadic.Schreier

open CFSG.ProperTwoGeneratedCore Matrix

theorem j1_vectors_nodup : J1Certificate.vectors.Nodup :=
  CertificateChecks.KernelSporSch.J1.vecFacts.1

theorem j1Vec_ne_zero : ∀ i : Fin 3080, j1Vec i ≠ 0 :=
  CertificateChecks.KernelSporSch.J1.vecFacts.2.1

theorem j1_first_mulVec :
    ∀ i : Fin 3080, j1_first_matrix *ᵥ j1Vec i = j1Vec (j1Idx j1A1List i) :=
  CertificateChecks.KernelSporSch.J1.vecFacts.2.2.1

theorem j1_second_mulVec :
    ∀ i : Fin 3080, j1_second_matrix *ᵥ j1Vec i = j1Vec (j1Idx j1A2List i) :=
  CertificateChecks.KernelSporSch.J1.vecFacts.2.2.2.1

theorem j1BasisMat_mul_inv : j1BasisMat * j1BasisInv = 1 :=
  CertificateChecks.KernelSporSch.J1.vecFacts.2.2.2.2

end CFSG.Sporadic.Schreier
