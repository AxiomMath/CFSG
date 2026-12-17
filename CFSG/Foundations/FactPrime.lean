module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum.Prime

/-!
# Primality facts for the small primes the library works over

Global `Fact (Nat.Prime p)` instances for the concrete primes `5, 7, 11, 17` (Mathlib already provides
`2` and `3`). Files that work over `ZMod p` or `GaloisField p n` for one of these primes import this module
instead of assuming `[Fact (Nat.Prime p)]` locally, which `linter.concreteInstances` rejects.
-/

public section

namespace CFSG.Foundations

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩

end CFSG.Foundations

end

namespace CFSG.StandardType

public theorem l04fHL5_not_both {n : ℕ} (h1 : 3 ∣ 2 ^ n - 1) (h2 : 3 ∣ 2 ^ n + 1) : False := by
  have h2' : 3 ∣ 2 := by
    have hsub : 3 ∣ (2 ^ n + 1) - (2 ^ n - 1) := Nat.dvd_sub h2 h1
    have heq : (2 ^ n + 1) - (2 ^ n - 1) = 2 := by
      have := Nat.one_le_two_pow (n := n); omega
    rwa [heq] at hsub
  norm_num at h2'

end CFSG.StandardType
