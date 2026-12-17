module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Ring.Defs

/-!
# Supplementary lemmas for `Mathlib.RingTheory.LocalRing.Defs`

Lemmas about notions from `Mathlib.RingTheory.LocalRing.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem sq_inv_sub_one_eq_zero {R : Type*} [Ring R] (u : Rˣ) (hu : ((u : R) - 1) ^ 2 = 0) :
    (((u⁻¹ : Rˣ) : R) - 1) ^ 2 = 0 := by
  have hab : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
  have hba : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := u.inv_mul
  have e1 : ((u⁻¹ : Rˣ) : R) - 1 = -(((u : R) - 1) * ((u⁻¹ : Rˣ) : R)) := by
    rw [sub_mul, hab, one_mul, neg_sub]
  have e2 : ((u⁻¹ : Rˣ) : R) * ((u : R) - 1) = ((u : R) - 1) * ((u⁻¹ : Rˣ) : R) := by
    rw [mul_sub, sub_mul, hba, hab, mul_one, one_mul]
  calc (((u⁻¹ : Rˣ) : R) - 1) ^ 2
      = ((u : R) - 1) * (((u⁻¹ : Rˣ) : R) * ((u : R) - 1)) * ((u⁻¹ : Rˣ) : R) := by
        rw [sq, e1, neg_mul_neg, mul_assoc, mul_assoc, mul_assoc]
    _ = ((u : R) - 1) ^ 2 * (((u⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R)) := by
        rw [e2, sq, mul_assoc, mul_assoc, mul_assoc]
    _ = 0 := by rw [hu, zero_mul]

end CFSG
