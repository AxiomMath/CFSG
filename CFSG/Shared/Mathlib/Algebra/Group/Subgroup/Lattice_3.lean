module

public import Mathlib.Algebra.Group.Subgroup.Lattice

namespace CFSG

public theorem exists_ne_one_of_ne_bot {G : Type*} [Group G] {H : Subgroup G} (h : H ≠ ⊥) :
    ∃ w ∈ H, w ≠ 1 := by
  by_contra hcon
  exact h ((Subgroup.eq_bot_iff_forall _).2 fun w hw => by_contra fun h' => hcon ⟨w, hw, h'⟩)

end CFSG
