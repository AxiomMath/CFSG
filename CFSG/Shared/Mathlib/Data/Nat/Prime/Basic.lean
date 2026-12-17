module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic

namespace CFSG.Quasithin.SBc15.L3

public theorem odd_dvd_two_pow {n k : ℕ} (hn : Odd n) (h : n ∣ 2 ^ k) : n = 1 :=
  Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hn)).symm h

end CFSG.Quasithin.SBc15.L3
