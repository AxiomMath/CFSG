module

public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import Certificates.Kernel.E8K.Glue
public import CFSG.GH74.KGroups.U33Inputs
public import CFSG.GroupTheory.E8GenFacts

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.AutE8U33

open CFSG.GH74.KGroups CFSG.GroupTheory


theorem e8GenFacts_QA : E8GenFacts ↥U33.QA.originalSubgroup :=
  CertificateChecks.KernelE8K.Glue.u33.1

theorem not_eight_le_card_of_le_QP (B : Subgroup (Equiv.Perm (Fin 28)))
    (hB : B ≤ U33.QP.originalSubgroup) (h2 : ∀ b ∈ B, b ^ 2 = 1) : ¬ 8 ≤ Nat.card B :=
  CertificateChecks.KernelE8K.Glue.u33.2 B hB h2

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.AutE8U33
