module

public import CFSG.Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.RingTheory.RootsOfUnity.Basic

namespace CFSG.Section1

public lemma eigenvalue_unit_mem_rootsOfUnity_of_pow_eq_one
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {f : Module.End ℂ V} {μ : ℂ} {n : ℕ} [NeZero n]
    (hpow : f ^ n = 1) (hμ : f.HasEigenvalue μ) :
    (Units.mk0 μ
      (eigenvalue_ne_zero_of_pow_eq_one (n := n) (show n ≠ 0 from NeZero.ne n) hpow hμ) : ℂˣ) ∈
        rootsOfUnity n ℂ := by
  rw [mem_rootsOfUnity]
  ext
  simpa using eigenvalue_pow_eq_one_of_pow_eq_one hpow hμ

end CFSG.Section1
