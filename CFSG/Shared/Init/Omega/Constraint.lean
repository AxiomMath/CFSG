module

public import Init.Prelude
import Init.Data.Int.Lemmas
import Init.Data.Int.Order
import Init.Omega.Constraint
import Init.Omega.Int
import Init.Omega.LinearCombo

namespace CFSG.KC.Co2R3.Snd

public theorem slot_eq {a b c d M : Nat} (hc : c < M) (hd : d < M) (h : a * M + c = b * M + d) :
    a = b ∧ c = d := by
  have h1 : (a * M + c) % M = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  have h2 : (b * M + d) % M = d := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
  have e2 : c = d := by rw [← h1, h, h2]
  subst e2
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h), rfl⟩

end CFSG.KC.Co2R3.Snd
