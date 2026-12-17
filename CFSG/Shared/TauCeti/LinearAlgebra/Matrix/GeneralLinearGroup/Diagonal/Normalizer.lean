module

public import CFSG.ClassicalGroups.Orthogonal.SumSquaresDefs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

namespace CFSG.ClassicalGroups.Orthogonal

public theorem swap_conj_negCoordGL_singleton {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {r s : ι} (hrs : r ≠ s) :
    TauCeti.permutationGL (k := K) (Equiv.swap r s) * negCoordGL (K := K) {r} *
        (TauCeti.permutationGL (k := K) (Equiv.swap r s))⁻¹ =
      negCoordGL (K := K) {s} := by
  have hswap : (Equiv.swap r s).symm = Equiv.swap r s := by
    simp
  have hfamily : (fun i => (if (Equiv.swap r s).symm i ∈ ({r} : Finset ι) then
        (-1 : Kˣ) else 1)) =
      fun i => if i ∈ ({s} : Finset ι) then (-1 : Kˣ) else 1 := by
    funext i
    rw [hswap]
    by_cases hir : i = r
    · subst hir
      simp [hrs, hrs.symm]
    by_cases his : i = s
    · subst his
      simp
    · simp [Equiv.swap_apply_of_ne_of_ne hir his, hir, his]
  simp only [negCoordGL]
  rw [TauCeti.mul_diagGL_of_coe_eq_permMatrix
    (g := TauCeti.permutationGL (k := K) (Equiv.swap r s))
    (π := (Equiv.swap r s)⁻¹) (TauCeti.permutationGL_coe _),
    mul_inv_cancel_right]
  change Matrix.GeneralLinearGroup.diagonal (fun i => (if (Equiv.swap r s).symm i ∈ ({r} : Finset ι) then
      (-1 : Kˣ) else 1)) =
    Matrix.GeneralLinearGroup.diagonal (fun i => if i ∈ ({s} : Finset ι) then (-1 : Kˣ) else 1)
  rw [hfamily]

end CFSG.ClassicalGroups.Orthogonal
