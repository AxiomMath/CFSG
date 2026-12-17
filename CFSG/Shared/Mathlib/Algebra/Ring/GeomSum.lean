module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Ring.GeomSum

namespace CFSG

public theorem three_dvd_two_pow_sub_one_of_even {n : ℕ} (hn : Even n) : 3 ∣ 2 ^ n - 1 := by
  have := Nat.pow_sub_one_dvd_pow_sub_one 2 (even_iff_two_dvd.1 hn)
  simpa using this

end CFSG
