module

public import CFSG.Quasithin.EmptyFaithful.S1422Basic

public section

namespace CFSG.Quasithin.H13.Q1410

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin

variable {G : Type} [Group G]

variable [Finite G] {K I S : Subgroup G}

theorem card_oTwoQuot_of_isL2Quot_one {X : Type*} [Group X] (h : IsL2Quot 1 X) :
    Nat.card X = 6 := by
  have := h.card le_rfl
  norm_num at this
  exact this

end CFSG.Quasithin.H13.Q1410

end
