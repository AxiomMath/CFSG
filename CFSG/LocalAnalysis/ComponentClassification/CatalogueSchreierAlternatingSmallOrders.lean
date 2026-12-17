module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
import CFSG.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.ComponentClassification.CatalogueSchreierAlternating

end CFSG.ComponentClassification.CatalogueSchreierAlternating

end

namespace CFSG.HardMathSupport.Curtis.Coordinator.SeitzOuter
open Equiv
open Equiv.Perm

public theorem factorization_perm_eight : (Nat.card (Perm (Fin 8))).factorization 3 = 2 := by
  rw [card_perm8]
  have h : (40320 : ℕ) = 3 ^ 2 * 4480 := by norm_num
  have h1 : (3 ^ 2 : ℕ).factorization 3 = 2 := by
    rw [Nat.Prime.factorization_pow Nat.prime_three]
    simp
  have h2 : (4480 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  rw [h, Nat.factorization_mul_apply_of_coprime (by norm_num), h1, h2]

end CFSG.HardMathSupport.Curtis.Coordinator.SeitzOuter
