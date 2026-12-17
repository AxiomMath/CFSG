module

public import CFSG.RankThree.PartOne.KF.R9Perm
public import CFSG.RankThree.PartOne.KF.U4Su3

namespace CFSG.RankThree.PartOne.LSTD
open Matrix
open CFSG
open CFSG.RankThree.PartOne
open CFSG.RankThree.PartOne.KFU
variable {K : Type} [Field K] {n : ℕ}

public theorem permGL_conj_eq_coordPerm (σ : Equiv.Perm (Fin n)) (g : GL (Fin n) K) :
    permGL σ * g * (permGL σ)⁻¹ = coordPerm K σ g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_permGL, coe_permGL_inv, coe_coordPerm]
  have h1 : (σ⁻¹.permMatrix K) * (g : Matrix (Fin n) (Fin n) K) =
      (g : Matrix (Fin n) (Fin n) K).submatrix (σ⁻¹ : Equiv.Perm (Fin n)) id :=
    PEquiv.toMatrix_toPEquiv_mul _ _
  have h2 : ((g : Matrix (Fin n) (Fin n) K).submatrix (σ⁻¹ : Equiv.Perm (Fin n)) id) *
      σ.permMatrix K = ((g : Matrix (Fin n) (Fin n) K).submatrix
        (σ⁻¹ : Equiv.Perm (Fin n)) id).submatrix id σ.symm :=
    PEquiv.mul_toMatrix_toPEquiv _ _
  rw [h1, h2]
  rfl

end CFSG.RankThree.PartOne.LSTD
