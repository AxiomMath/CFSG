module

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
import CFSG.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CFSG.Shared.Mathlib.Algebra.BigOperators.Group.Finset.Basic_3

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC

namespace I294OD

open Matrix

section Eigen

variable {K : Type*} [Field K] {n : ℕ}

def eigProj (A : Matrix (Fin n) (Fin n) K) (ω : K) (p i : ℕ) (v : Fin n → K) : Fin n → K :=
  ∑ j ∈ Finset.range p, ω ^ (i * j) • ((A ^ j) *ᵥ v)

theorem mulVec_eigProj (A : Matrix (Fin n) (Fin n) K) {ω : K} {p : ℕ} (hp : 0 < p)
    (hA : A ^ p = 1) (hω : ω ^ p = 1) (i : ℕ) (v : Fin n → K) :
    A *ᵥ eigProj A ω p i v = (ω ^ i)⁻¹ • eigProj A ω p i v := by
  have hω0 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  have key : ω ^ i • (A *ᵥ eigProj A ω p i v) = eigProj A ω p i v := by
    have h := LieType.SeitzGeneration.HeisP.sum_range_shift (fun j => ω ^ (i * j) • ((A ^ j) *ᵥ v)) p (by
      simp only [mul_zero, pow_zero, one_smul, Matrix.one_mulVec]
      rw [mul_comm, pow_mul, hω, one_pow, one_smul, hA, Matrix.one_mulVec])
    unfold eigProj
    rw [Matrix.mulVec_sum, Finset.smul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', smul_comm, smul_smul, ← pow_add,
      mul_add, mul_one]
  calc A *ᵥ eigProj A ω p i v = (ω ^ i)⁻¹ • (ω ^ i • (A *ᵥ eigProj A ω p i v)) :=
        (inv_smul_smul₀ (pow_ne_zero i hω0) _).symm
    _ = (ω ^ i)⁻¹ • eigProj A ω p i v := by rw [key]

theorem sum_eigProj (A : Matrix (Fin n) (Fin n) K) {ω : K} {p : ℕ}
    (hω : IsPrimitiveRoot ω p) (hp : 0 < p) (v : Fin n → K) :
    ∑ i ∈ Finset.range p, eigProj A ω p i v = (p : K) • v := by
  unfold eigProj
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    have hne : ω ^ j ≠ 1 := hω.pow_ne_one_of_pos_of_lt hj0 (Finset.mem_range.1 hj)
    have hpow : (ω ^ j) ^ p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    have h1 : (∑ i ∈ Finset.range p, (ω ^ j) ^ i) * (ω ^ j - 1) = (ω ^ j) ^ p - 1 :=
      geom_sum_mul _ _
    rw [hpow, sub_self] at h1
    have hgeom : ∑ i ∈ Finset.range p, ω ^ (i * j) = 0 := by
      simpa only [pow_mul'] using (mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hne)
    rw [hgeom, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.2 hp) h

theorem top_le_span_eigenvectors (A : Matrix (Fin n) (Fin n) K) {ω : K} {p : ℕ}
    (hω : IsPrimitiveRoot ω p) (hp : 0 < p) (hpK : (p : K) ≠ 0) (hA : A ^ p = 1) :
    ⊤ ≤ Submodule.span K {w : Fin n → K | ∃ μ : K, A *ᵥ w = μ • w} := by
  intro v _
  have hv : v = (p : K)⁻¹ • ∑ i ∈ Finset.range p, eigProj A ω p i v := by
    rw [sum_eigProj A hω hp v, inv_smul_smul₀ hpK]
  rw [hv]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_)
  exact ⟨_, mulVec_eigProj A hp hA hω.pow_eq_one i v⟩

end Eigen

section Basis

variable {K : Type*} [Field K] {n : ℕ}

end Basis

section Torus

variable {K : Type*} [Field K] {n : ℕ}


end Torus

end I294OD

end CFSG.LocalAnalysis.RankFourTheoremC
