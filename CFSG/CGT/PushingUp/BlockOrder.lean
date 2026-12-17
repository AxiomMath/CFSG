module

public import CFSG.CGT.PushingUp.Defs

public section

namespace CFSG.CGT.PushingUp

open CFSG CFSG.RankThree.PartOne
open scoped Pointwise

variable {G : Type} [Group G]

theorem arrow_le {X Y : Subgroup G} (h : Arrow X Y) : X ≤ Y := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, hXY, _⟩
  · exact le_rfl
  · exact hXY

theorem arrow_refl (X : Subgroup G) : Arrow X X := Or.inl rfl

end CFSG.CGT.PushingUp
