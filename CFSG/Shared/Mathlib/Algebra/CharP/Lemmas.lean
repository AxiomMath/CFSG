module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.IsField

namespace CFSG.ComponentClassification.GMS78.VLike
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
public theorem pow_two_pow_injective (m : ℕ) : Function.Injective fun x : K => x ^ 2 ^ m := by
  intro x y hxy
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hxy' : x ^ 2 ^ m = y ^ 2 ^ m := hxy
  have h : (x - y) ^ 2 ^ m = 0 := by rw [sub_pow_char_pow, hxy', sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_pos (by norm_num) m).ne' |>.mp h)

end CFSG.ComponentClassification.GMS78.VLike
