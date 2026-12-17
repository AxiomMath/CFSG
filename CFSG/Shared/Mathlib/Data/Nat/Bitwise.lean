module

public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Bitwise

namespace CFSG

public theorem or_add {x y k : ℕ} (hx : x < 2 ^ k) (hy : 2 ^ k ∣ y) : x ||| y = x + y := by
  obtain ⟨q, rfl⟩ := hy
  rw [Nat.lor_comm, Nat.mul_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx,
    Nat.add_comm]

end CFSG

namespace CFSG.Monster.B.TwoA.Sp8.P0Rank

public theorem xor_mod_two (a b : ℕ) :
    (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  have h := Nat.xor_mod_two_pow (a := a) (b := b) (n := 1)
  simpa using h

end CFSG.Monster.B.TwoA.Sp8.P0Rank
