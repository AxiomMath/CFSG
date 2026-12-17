module

public import CFSG.LocalAnalysis.ComponentClassification.GSThmBCatalog8Sp4
import CFSG.GH74.Orders.LieType

namespace CFSG.ComponentClassification.GSThmB.Catalog82A10

public theorem card_sec8 {Y : Type} [Group Y] {p f : ℕ} (h : IsSec8JType Y p f) :
    Nat.card Y = Open.ordA 1 (p ^ (2 * f)) := by
  rcases h with hL | ⟨rfl, rfl, ⟨eA⟩⟩
  · exact GH74.card_of_lieModel_PSL (by norm_num) hL
  · rw [Nat.card_congr eA.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    decide

end CFSG.ComponentClassification.GSThmB.Catalog82A10
