module

public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD

public section

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.SevenCensus

variable {G : Type*} [Group G]

section Exponents

variable {p₁ p₂ : G} (h₁ : p₁ ^ 7 = 1) (h₂ : p₂ ^ 7 = 1) (hc : Commute p₁ p₂)
include h₁ h₂ hc

omit hc in
theorem pw_mod (a b : ℕ) : p₁ ^ a * p₂ ^ b = p₁ ^ (a % 7) * p₂ ^ (b % 7) := by
  conv_lhs => rw [← Nat.mod_add_div a 7, ← Nat.mod_add_div b 7]
  rw [pow_add, pow_add, pow_mul, pow_mul, h₁, h₂, one_pow, one_pow, mul_one, mul_one]

end Exponents

variable [Finite G]

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.SevenCensus
