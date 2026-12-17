module

public import CFSG.LieType.Universal.Spin.Roots.TypeD
public import CFSG.LocalAnalysis.StandardType.GGCoxeterLabelCLLDType

namespace CFSG.StandardType
open CFSG.LieType.RootSystem
open CFSG.LieType.Universal.Spin

public theorem pnd_coxeterMatrixD_eq (r : ℕ) :
    ggCoxeterMatrixD r = coxeterMatrix (isFiniteType_cartanD r) := by
  ext i j
  rw [ggCoxeterMatrixD_apply,
    show CartanMatrix.D r i.rev j.rev = cartanD r i j by rw [cartanD_eq]; rfl]
  simp only [coxeterMatrix, CFSG.LieType.RootSystem.coxeterMatrixOfCartanMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    simp [cartanD, TauCeti.coxeterOrder_four]
  · rw [ite_eq_right hij]
    have hsymm : cartanD r j i = cartanD r i j := by
      rw [cartanD_eq]
      exact (CartanMatrix.D_isSymm r).apply i.rev j.rev
    rw [hsymm]
    have h01 : cartanD r i j = -1 ∨ cartanD r i j = 0 := by
      rw [cartanD_eq]
      have := i.isLt
      have := j.isLt
      simp only [CartanMatrix.D, Matrix.submatrix_apply, Matrix.of_apply, Fin.ext_iff, Fin.val_rev]
      split_ifs <;> omega
    rcases h01 with h | h
    · rw [h]
      simp [TauCeti.coxeterOrder_one]
    · rw [h]
      simp [TauCeti.coxeterOrder_zero]

end CFSG.StandardType
