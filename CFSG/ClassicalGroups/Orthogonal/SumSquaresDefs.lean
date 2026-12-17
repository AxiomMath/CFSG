module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

public section

namespace CFSG.ClassicalGroups.Orthogonal

@[expose] def sumSqForm {ι K : Type*} [Fintype ι] [Semiring K] (v : ι → K) : K := v ⬝ᵥ v

@[expose] def negCoordGL {ι K : Type*} [Fintype ι] [DecidableEq ι] [Ring K] (s : Finset ι) :
    GL ι K :=
  Matrix.GeneralLinearGroup.diagonal fun i => if i ∈ s then -1 else 1

end CFSG.ClassicalGroups.Orthogonal

end

namespace CFSG.ClassicalGroups.Orthogonal

public theorem negCoordGL_singleton_mul_self {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (r : ι) :
    negCoordGL (K := K) {r} * negCoordGL (K := K) {r} = 1 := by
  simp only [negCoordGL]
  rw [← map_mul, ← map_one (Matrix.GeneralLinearGroup.diagonal (R := K) (n := ι))]
  refine congrArg (Matrix.GeneralLinearGroup.diagonal (R := K) (n := ι)) ?_
  funext i
  simp only [Pi.mul_apply, Pi.one_apply]
  split_ifs <;> simp

end CFSG.ClassicalGroups.Orthogonal

namespace CFSG.ClassicalGroups.Orthogonal

public theorem negCoordGL_singleton_mul_singleton {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] {r s : ι} (hrs : r ≠ s) :
    negCoordGL (K := K) {r} * negCoordGL (K := K) {s} = negCoordGL (K := K) {r, s} := by
  simp only [negCoordGL]
  rw [← map_mul]
  refine congrArg (Matrix.GeneralLinearGroup.diagonal (R := K) (n := ι)) ?_
  funext i
  by_cases hir : i = r
  · subst hir
    simp [hrs]
  by_cases his : i = s
  · subst his
    simp [hir]
  · simp [hir, his]

end CFSG.ClassicalGroups.Orthogonal
