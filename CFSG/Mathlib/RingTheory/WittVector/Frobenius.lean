module

public import Init.Core
public import Init.SimpLemmas
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Supplementary lemmas for `Mathlib.RingTheory.WittVector.Frobenius`

Lemmas about notions from `Mathlib.RingTheory.WittVector.Frobenius` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem aeval_comm_of_linear {A B : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B] (f : Module.End (ZMod 2) A)
    (g : Module.End (ZMod 2) B) (ι : A →ₗ[ZMod 2] B) (hι : ∀ x, ι (f x) = g (ι x))
    (p : Polynomial (ZMod 2)) (x : A) :
    ι (Polynomial.aeval f p x) = Polynomial.aeval g p (ι x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a =>
    simp only [Polynomial.aeval_C, Module.algebraMap_end_apply, map_smul]
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a ih =>
    have hsplit : (Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial (ZMod 2)) =
        Polynomial.C a * Polynomial.X ^ n * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [hsplit, map_mul (Polynomial.aeval f), map_mul (Polynomial.aeval g), Polynomial.aeval_X,
      Polynomial.aeval_X, mul_apply_eq_comp, mul_apply_eq_comp, ih (f x), hι x]

end CFSG
