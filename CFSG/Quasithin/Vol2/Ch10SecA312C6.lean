module

public import CFSG.LocalAnalysis.EvenSmallLie.CatalogOrdersSporadic
import CFSG.Adapters.StatedClassicalUnitaryOrders
public import CFSG.Quasithin.Vol2.Ch10SecA312C3

public section

namespace CFSG.Quasithin.Vol2.Ch10.A312C

open CFSG.Open CFSG.Quasithin CFSG.Blueprint

variable {Y : Type} [Group Y]

theorem card_l32 (h : IsPSL 3 2 1 Y) : Nat.card Y = 168 := by rw [card_of_isPSL h]; decide
theorem card_l34 (h : IsPSL 3 2 2 Y) : Nat.card Y = 20160 := by rw [card_of_isPSL h]; decide
theorem card_l42 (h : IsPSL 4 2 1 Y) : Nat.card Y = 20160 := by rw [card_of_isPSL h]; decide
theorem card_l52 (h : IsPSL 5 2 1 Y) : Nat.card Y = 9999360 := by rw [card_of_isPSL h]; decide

theorem card_su35 (h : IsSU3 5 Y) : Nat.card Y = 378000 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [card_of_isSU3 h]
  norm_num

theorem card_m11 (h : IsSporadic .M11 Y) : Nat.card Y = 7920 := by
  obtain ⟨φ⟩ := h; rw [Nat.card_congr φ.toEquiv]; exact CFSG.Sporadic.Mathieu.card_M11
theorem card_j1 (h : IsSporadic .J1 Y) : Nat.card Y = 175560 := by
  obtain ⟨φ⟩ := h; rw [Nat.card_congr φ.toEquiv]; exact CFSG.Sporadic.J1.card_J1

end CFSG.Quasithin.Vol2.Ch10.A312C
