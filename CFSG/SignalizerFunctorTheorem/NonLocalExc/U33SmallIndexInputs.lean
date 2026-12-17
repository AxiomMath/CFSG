module

public import CFSG.GH74.KGroups.U33Inputs

public section

namespace CFSG.SignalizerFunctorTheorem.NonLocalExc

open CFSG.GH74.KGroups CFSG.GH74.KGroups.U33

@[expose] def Bsub : Subgroup (Equiv.Perm (Fin 28)) :=
  QP.originalSubgroup ⊓ MulAction.stabilizer (Equiv.Perm (Fin 28)) (0 : Fin 28)

@[expose] def Bl : List (Equiv.Perm (Fin 28)) := (elemsT QP).filter fun g => decide (g 0 = 0)

@[expose] def Pl : List (Equiv.Perm (Fin 28)) := Bl.filter fun g => decide (g ^ 3 = 1)

end CFSG.SignalizerFunctorTheorem.NonLocalExc

end

namespace CertificateChecks.KernelMisc.U33B
open Equiv
open CFSG.GH74.KGroups.U33
open CFSG.SignalizerFunctorTheorem.NonLocalExc
set_option maxRecDepth 400000

public theorem mem_B {g : Perm (Fin 28)} : g ∈ Bsub ↔ g ∈ QP.originalSubgroup ∧ g 0 = 0 := by
  simp [Bsub, MulAction.mem_stabilizer_iff]

end CertificateChecks.KernelMisc.U33B
