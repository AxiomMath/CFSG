module

public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Supplementary lemmas for `Mathlib.Topology.Compactification.OnePoint.ProjectiveLine`

Lemmas about notions from `Mathlib.Topology.Compactification.OnePoint.ProjectiveLine` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem xi26_gl2_mem_center_of_onePoint_trivial
    (K : Type*) [Field K] [DecidableEq K]
    (g : GL (Fin 2) K) (hfix : ∀ x : OnePoint K, g • x = x) :
    g ∈ Subgroup.center (GL (Fin 2) K) := by
  have h10 : g 1 0 = 0 :=
    OnePoint.smul_infty_eq_self_iff.mp (hfix (OnePoint.infty : OnePoint K))
  have hzero := hfix (↑(0 : K) : OnePoint K)
  rw [OnePoint.smul_some_eq_ite] at hzero
  have h11 : g 1 1 ≠ 0 := by
    intro h
    simp [h10, h] at hzero
  have h01 : g 0 1 = 0 := by
    simp [h10, h11] at hzero
    exact hzero
  have hone := hfix (↑(1 : K) : OnePoint K)
  rw [OnePoint.smul_some_eq_ite] at hone
  have hdiag : g 0 0 = g 1 1 := by
    simp [h10, h01, h11] at hone
    exact (div_eq_one_iff_eq h11).mp hone
  apply Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
  refine ⟨g 0 0, ?_⟩
  symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.scalar_apply, h10, h01, hdiag]

theorem xi26_gl2_scalar_smul_onePoint
    (K : Type*) [Field K] [DecidableEq K]
    (a : Kˣ) (x : OnePoint K) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) a • x = x := by
  cases x with
  | infty =>
      rw [OnePoint.smul_infty_eq_self_iff]
      simp
  | coe x =>
      rw [OnePoint.smul_some_eq_ite]
      simp [Units.ne_zero]

end CFSG
