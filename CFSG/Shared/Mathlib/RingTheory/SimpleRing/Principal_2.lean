module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG

public theorem charP_three_of_card_three {F : Type} [Field F] [Finite F] (hF : Nat.card F = 3) : CharP F 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fintype F := Fintype.ofFinite F
  exact charP_of_card_eq_prime_pow (p := 3) (f := 1) (by rw [← Nat.card_eq_fintype_card, hF]; rfl)

end CFSG

namespace CFSG
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem exists_sq_eq (a : K) : ∃ b : K, b ^ 2 = a :=
  Finite.surjective_of_injective (f := fun x : K => x ^ 2) CharTwo.sq_injective a

end CFSG
