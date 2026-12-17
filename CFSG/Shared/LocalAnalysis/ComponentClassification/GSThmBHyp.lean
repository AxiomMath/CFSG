module

public import CFSG.LocalAnalysis.ComponentClassification.GSThmBHyp

namespace CFSG.ComponentClassification.GSThmB.Hyp52
open CFSG
open Subgroup
variable {X : Type} [Group X] [Finite X] (h : Hyp52 X)

public theorem T_le_normalizer : h.T ≤ normalizer (h.B : Set X) :=
  fun _ hy => (mem_inf.mp (mem_inf.mp hy).1).2

end CFSG.ComponentClassification.GSThmB.Hyp52
