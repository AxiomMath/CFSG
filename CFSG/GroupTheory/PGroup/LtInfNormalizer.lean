module

public import Mathlib.GroupTheory.Nilpotent
import CFSG.Mathlib.GroupTheory.Nilpotent

public section

namespace CFSG.GroupTheory

variable {G : Type*} [Group G]

theorem lt_inf_normalizer_of_isPGroup {p : ℕ} [Fact p.Prime] {P S : Subgroup G} [Finite ↥P]
    (hP : IsPGroup p P) (hSP : S < P) : S < P ⊓ Subgroup.normalizer (S : Set G) := by
  have : Group.IsNilpotent P := hP.isNilpotent
  exact lt_inf_normalizer hSP

end CFSG.GroupTheory
