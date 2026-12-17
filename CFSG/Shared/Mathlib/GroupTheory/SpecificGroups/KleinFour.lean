module

public import Mathlib.GroupTheory.SpecificGroups.KleinFour

namespace CFSG
variable {G : Type*} [Group G]

public theorem kleinFour_sq {P : Subgroup G} (hP : IsKleinFour P) {p : G} (hp : p ∈ P) : p ^ 2 = 1 := by
  rw [sq]
  exact congrArg Subtype.val (@IsKleinFour.mul_self P _ hP ⟨p, hp⟩)

end CFSG
