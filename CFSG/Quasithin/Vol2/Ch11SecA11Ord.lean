module

public import CFSG.Assembly.OrderReductions.LinearOrders
public import CFSG.LieType.Ree.SuzukiOrder
import CFSG.Adapters.StatedClassicalOrders
public import CFSG.Quasithin.Background.A3StructureDefs

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecA

open CFSG.Assembly.LowTwoRank (StatedSL StatedProj projectiveSpecialLinearGroupEquivStatedProj)

variable {X : Type} [Group X]

theorem card_of_isSL2 {p : ℕ} (hp : p.Prime) (h : IsSL2 p X) : Nat.card X = p * (p ^ 2 - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv,
    OrderReductions.LinearOrders.card_specialLinear (ZMod p) 2 (by norm_num), Nat.card_zmod]
  simp

end CFSG.Quasithin.Vol2.Ch11.SecA
