module

public import CFSG.Quasithin.EmptyFaithfulMultiple.Families

namespace CFSG.Quasithin.EmptyFaithfulMultiple
open CFSG.Open
open CFSG.Quasithin
variable {G : Type*} [Group G] {T : Subgroup G} {Y : Subgroup G}

public theorem IsYFamily.pCoreOf_sup_ne_bot (hY : IsYFamily T Y) : pCoreOf 2 (Y ⊔ T) ≠ ⊥ := by
  rcases hY.1 with h | h
  · exact h.2.2.1
  · exact h.2.2.1.2

end CFSG.Quasithin.EmptyFaithfulMultiple
