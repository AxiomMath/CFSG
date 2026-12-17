module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.Field.IsField

namespace CFSG.LocalAnalysis.ComponentInitial.FieldFourCover
variable {k : Type} [Field k] [Finite k]

public theorem charP_two_of_card (hk : Nat.card k = 4) : CharP k 2 := by
  have := Fintype.ofFinite k
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact charP_of_card_eq_prime_pow (f := 2) (by rw [← Nat.card_eq_fintype_card, hk]; norm_num)

end CFSG.LocalAnalysis.ComponentInitial.FieldFourCover
