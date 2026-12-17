module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.ReducedSylow

public section

namespace CFSG.QuasithinUnique.SteinbergBY

open CFSG CFSG.QuasithinUnique.Setup

variable {G : Type*} [Group G]

theorem hasNoTwoQuotient_of_le_oddOrderSubgroup {Z : Subgroup G}
    (h : Z ≤ oddOrderSubgroup Z) : HasNoTwoQuotient Z := by
  have heq : oddOrderSubgroup Z = Z := le_antisymm (oddOrderSubgroup_le Z) h
  have := hasNoTwoQuotient_oddOrderSubgroup Z
  rwa [heq] at this

end CFSG.QuasithinUnique.SteinbergBY
