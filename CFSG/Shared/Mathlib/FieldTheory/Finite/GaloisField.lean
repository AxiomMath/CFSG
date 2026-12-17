module

public import Mathlib.FieldTheory.Finite.GaloisField
import CFSG.Mathlib.FieldTheory.Finite.GaloisField

namespace CFSG.RankThree.PartTwo.Sec4.RonanK429F

public theorem pow_four_gf4 (x : GaloisField 2 2) : x ^ 4 = x := by
  let : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have h := FiniteField.pow_card x
  rw [← Nat.card_eq_fintype_card, card_galoisField_two_two] at h
  exact h

end CFSG.RankThree.PartTwo.Sec4.RonanK429F
