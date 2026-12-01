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
