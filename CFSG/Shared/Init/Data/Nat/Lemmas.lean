module

public import Init.Data.Fin.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Mod

namespace CFSG

public theorem exists_third : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by decide

end CFSG

namespace CFSG.ComponentClassification.GMS78.RuCode

public theorem fin8_cases :
    ∀ t : Fin 8, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by
  decide

end CFSG.ComponentClassification.GMS78.RuCode

namespace CFSG

public theorem cover' {L N : Nat} {P : Nat → Prop} (hL : 0 < L)
    (h : ∀ s < N, ∀ i, L * s ≤ i → i < L * s + L → P i) : ∀ i < L * N, P i := by
  intro i hi
  refine h (i / L) (Nat.div_lt_of_lt_mul hi) i (Nat.mul_div_le i L) ?_
  have := Nat.lt_mul_div_succ i hL
  rw [Nat.mul_add, Nat.mul_one] at this
  exact this

end CFSG
