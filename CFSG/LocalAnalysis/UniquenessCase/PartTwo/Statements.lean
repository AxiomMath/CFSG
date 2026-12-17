module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Basic

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {G : Type} [Group G] [Finite G]

@[expose] def Thm1669 (D : Data G) : Prop :=
  ∀ V₀ V : Subgroup G, Hyp125 D V₀ V → Nat.card V₀ ≤ 4 → MBarGT D.M V₀ V 3

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
