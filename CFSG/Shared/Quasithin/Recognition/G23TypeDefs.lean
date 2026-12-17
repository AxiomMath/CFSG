module

public import CFSG.Quasithin.Recognition.G23TypeDefs
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace CFSG.GH74.QTGen4.Recog.G23.P7
open scoped commutatorElement
open CFSG.Quasithin.G23Type
variable {G : Type} [Group G] {H : Subgroup G} {H₁ : Subgroup G} {H₂ : Subgroup G}

public theorem card_H₂ (hone : G23One H H₁ H₂) : Nat.card H₂ = 24 := by
  obtain ⟨ψ⟩ := hone.iso_two
  rw [Nat.card_congr ψ.toEquiv, sl23_card]

end CFSG.GH74.QTGen4.Recog.G23.P7
