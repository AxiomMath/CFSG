module

public import CFSG.LocalAnalysis.WeakClosure81.SevenKSymplectic
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open Subgroup

public theorem isSymplecticTransvectionIn_conj {k : ℕ} {F : Type} [Field F] {g : ↥(StatedSp k F)}
    (hg : SevenK.IsSymplecticTransvectionIn k g) (h : ↥(StatedSp k F)) :
    SevenK.IsSymplecticTransvectionIn k (h * g * h⁻¹) := by
  unfold SevenK.IsSymplecticTransvectionIn at hg ⊢
  rw [rank_sub_one_conj g h]
  exact hg

end CFSG.LocalAnalysis.WeakClosure81
