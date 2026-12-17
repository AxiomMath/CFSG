module

public import Mathlib.Data.Nat.Factors
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Finset
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.Quasithin.H13.L319

theorem cartan_three_power_of_primes {n : ℕ} (hn : 2 ≤ n)
    (hprime : ∀ {d : ℕ}, Nat.Prime d → d ∣ 2 ^ n - 1 → d = 3) : n = 2 := by
  have h4 : 4 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hn
    simpa using this
  have hne : 2 ^ n - 1 ≠ 0 := by omega
  exact cartan_three_power hn (Nat.eq_prime_pow_of_unique_prime_dvd (p := 3) hne hprime)

end CFSG.Quasithin.H13.L319
