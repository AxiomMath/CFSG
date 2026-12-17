module

public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.NumberTheory.ClassNumber.Finite`

Lemmas about notions from `Mathlib.NumberTheory.ClassNumber.Finite` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem finiteOrder_trace_integral
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) {n : ℕ} (hn : 0 < n) (hpow : f ^ n = 1) :
    IsIntegral ℤ (LinearMap.trace ℂ V f) := by
  let s : Multiset ℂ := (LinearMap.charpoly f).roots
  have hroot_pow : ∀ z ∈ s, z ^ n = 1 := by
    intro z hz
    have heig : f.HasEigenvalue z :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly f z).2
        (Polynomial.isRoot_of_mem_roots hz)
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hvpow := hv.pow_apply n
    rw [hpow, one_apply_eq_self] at hvpow
    have hzsmul : (z ^ n - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← hvpow, sub_self]
    rcases smul_eq_zero.mp hzsmul with hz | hvzero
    · exact sub_eq_zero.mp hz
    · exact (hv.2 hvzero).elim
  have hroot_integral : ∀ z ∈ s, IsIntegral ℤ z := by
    intro z hz
    apply IsIntegral.of_pow hn
    rw [hroot_pow z hz]
    exact isIntegral_one
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits
    (f := f) (IsAlgClosed.splits (LinearMap.charpoly f))]
  exact IsIntegral.multiset_sum hroot_integral

end CFSG
