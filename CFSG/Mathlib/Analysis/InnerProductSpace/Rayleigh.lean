module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.Analysis.InnerProductSpace.Rayleigh`

Lemmas about notions from `Mathlib.Analysis.InnerProductSpace.Rayleigh` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe v

namespace CFSG

lemma eigenspace_finrank_pos
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {f : Module.End ℂ V} (mu : f.Eigenvalues) :
    0 < Module.finrank ℂ (f.eigenspace (mu : ℂ)) := by
  have hmu : f.HasEigenvalue (mu : ℂ) :=
    Module.End.hasEigenvalue_of_hasGenEigenvalue mu.property
  rcases hmu.exists_hasEigenvector with ⟨w, hw⟩
  rw [Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨w, ?_⟩, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    exact hw.apply_eq_smul
  · intro hzero
    apply hw.2
    simpa using congrArg Subtype.val hzero

lemma eigenvalue_pow_eq_one_of_pow_eq_one
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {f : Module.End ℂ V} {μ : ℂ} {n : ℕ}
    (hpow : f ^ n = 1) (hμ : f.HasEigenvalue μ) :
    μ ^ n = 1 := by
  rcases hμ.exists_hasEigenvector with ⟨v, hv⟩
  have hvpow : (f ^ n) v = μ ^ n • v := hv.pow_apply n
  have hv_eq : v = μ ^ n • v := by
    simpa [hpow] using hvpow
  have hsmul : (1 - μ ^ n) • v = 0 := by
    rw [sub_smul, one_smul, ← hv_eq, sub_self]
  rcases smul_eq_zero.mp hsmul with hzero | hzero
  · exact (sub_eq_zero.mp hzero).symm
  · exact (hv.2 hzero).elim

end CFSG

end

namespace CFSG.Section1

public lemma eigenvalue_ne_zero_of_pow_eq_one
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {f : Module.End ℂ V} {μ : ℂ} {n : ℕ}
    (hn : n ≠ 0) (hpow : f ^ n = 1) (hμ : f.HasEigenvalue μ) :
    μ ≠ 0 := by
  have hμpow : μ ^ n = 1 := eigenvalue_pow_eq_one_of_pow_eq_one hpow hμ
  intro hzero
  rw [hzero] at hμpow
  simp [hn] at hμpow

end CFSG.Section1
