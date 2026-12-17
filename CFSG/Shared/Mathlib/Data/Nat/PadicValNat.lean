module

public import Mathlib.Data.Nat.PadicValNat

namespace CFSG

public theorem padicValNat_two_of_odd {x : ℕ} (hx : Odd x) : padicValNat 2 x = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd hx.not_two_dvd_nat

end CFSG
