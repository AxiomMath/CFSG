module

public import Mathlib.Data.Nat.Choose.Basic

namespace CFSG

public theorem cent_choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  have := Nat.choose_succ_succ n 1
  simpa [Nat.choose_one_right, Nat.add_comm] using this

end CFSG
