module

public import CFSG.Blueprint.Catalog
import CFSG.LieType.Ree.SuzukiOrder
import CFSG.Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.RankThree.PartTwo.KFacts.KP7
open CFSG.Blueprint
open scoped commutatorElement
variable {H : Type} [Group H] {p : ℕ} {f : ℕ}

public theorem three_not_dvd_card (h : SuzukiModel H p f) : ¬ 3 ∣ Nat.card H := by
  obtain ⟨-, a, -, K, _, _, rfl, hK, ⟨e⟩⟩ := h
  rw [Nat.card_congr e.toEquiv, CFSG.LieType.Ree.suzuki_order hK]
  exact not_three_dvd_suzuki_order a

end CFSG.RankThree.PartTwo.KFacts.KP7
