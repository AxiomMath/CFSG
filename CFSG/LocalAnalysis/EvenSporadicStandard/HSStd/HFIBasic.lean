module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HSStd.HL34Cent
import CFSG.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.EvenSporadicStandard.HSStd.HFI

open Equiv Equiv.Perm Subgroup CFSG.EvenSporadicStandard.HSStd.HL34

theorem card_centralizer_of_good {D : Type*} [Group D] {x : D}
    (e : Nonempty (↥(centralizer ({x} : Set D)) ≃* Multiplicative (ZMod 2) × Perm (Fin 5))) :
    Nat.card ↥(centralizer ({x} : Set D)) = 240 := by
  obtain ⟨e⟩ := e
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, card_perm_five]
  have : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  rw [this]

end CFSG.EvenSporadicStandard.HSStd.HFI
