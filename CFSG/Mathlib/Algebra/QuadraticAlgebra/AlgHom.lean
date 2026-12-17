module

public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Supplementary lemmas for `Mathlib.Algebra.QuadraticAlgebra.AlgHom`

Lemmas about notions from `Mathlib.Algebra.QuadraticAlgebra.AlgHom` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped Matrix in
open QuadraticAlgebra in
theorem k328r7p_omega_pow_three (F : Type) [Field F] [CharP F 2] :
    (ω : QuadraticAlgebra F 1 1) ^ 3 = 1 := by
  have h2 : (ω : QuadraticAlgebra F 1 1) ^ 2 = 1 + ω := by
    rw [QuadraticAlgebra.omega_pow_two_eq_add]; simp
  have h2L : (2 : QuadraticAlgebra F 1 1) = 0 := by
    apply QuadraticAlgebra.ext
    · exact CharTwo.two_eq_zero
    · rfl
  calc (ω : QuadraticAlgebra F 1 1) ^ 3 = ω * ω ^ 2 := by ring
    _ = ω * (1 + ω) := by rw [h2]
    _ = 1 := by
      rw [mul_add, mul_one, ← pow_two, h2]
      calc ω + (1 + ω) = (1 : QuadraticAlgebra F 1 1) + 2 * ω := by ring
        _ = 1 + 0 := by rw [h2L, zero_mul]
        _ = 1 := by rw [add_zero]

end CFSG
