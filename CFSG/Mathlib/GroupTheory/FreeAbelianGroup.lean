module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Tactic.Group

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.FreeAbelianGroup`

Lemmas about notions from `Mathlib.GroupTheory.FreeAbelianGroup` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem isConj_of_odd_pow {G : Type*} [Group G] {x y : G} (hx : x * x = 1) (hy : y * y = 1)
    {m : ℕ} (hm : Odd m) (hc : (x * y) ^ m = 1) : IsConj x y := by
  obtain ⟨k, rfl⟩ := hm
  rw [isConj_iff]
  set r := x * y with hr_def
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have hyi : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have hr : x * r * x⁻¹ = r⁻¹ := by
    rw [hr_def, _root_.mul_inv_rev, hxi, hyi, ← mul_assoc, hx, one_mul]
  set A := r ^ k with hA_def
  have hA : x * A * x⁻¹ = A⁻¹ := by
    rw [hA_def, ← conj_pow, hr, inv_pow]
  have h1 : x * A⁻¹ * x⁻¹ = A := by
    calc x * A⁻¹ * x⁻¹ = (x * A * x⁻¹)⁻¹ := by group
      _ = A := by rw [hA, inv_inv]
  have hA' : x * A⁻¹ = A * x := by
    calc x * A⁻¹ = x * A⁻¹ * x⁻¹ * x := by group
      _ = A * x := by rw [h1]
  have hr2 : r ^ (2 * k) = r⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, hc]
  refine ⟨A, ?_⟩
  calc A * x * A⁻¹ = A * (x * A⁻¹) := by group
    _ = A * (A * x) := by rw [hA']
    _ = r ^ (2 * k) * x := by rw [hA_def, ← mul_assoc, ← pow_add, two_mul]
    _ = r⁻¹ * x := by rw [hr2]
    _ = y := by rw [hr_def, _root_.mul_inv_rev, hxi, hyi, mul_assoc, hx, mul_one]

end CFSG
