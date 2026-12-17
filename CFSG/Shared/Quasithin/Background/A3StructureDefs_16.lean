module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.LieType.Ree.SuzukiOrder
import CFSG.Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.Quasithin.H13.A6.SzCase

public theorem not_three_dvd_of_isSz {X : Type} [Group X] {n : ℕ}
    (h : IsSz n X) : ¬ 3 ∣ Nat.card X := by
  obtain ⟨-, a, -, F, _, _, rfl, hF, ⟨e⟩⟩ := h
  rw [Nat.card_congr e.toEquiv, CFSG.LieType.Ree.suzuki_order hF]
  exact not_three_dvd_suzuki_order a

end CFSG.Quasithin.H13.A6.SzCase
