module

public import Mathlib.Data.Nat.Prime.Defs

namespace CFSG

public theorem not_dvd_two {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : ¬ r ∣ 2 := fun h =>
  hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)

end CFSG
