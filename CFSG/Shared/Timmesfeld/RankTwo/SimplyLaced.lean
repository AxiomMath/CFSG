module

public import CFSG.LieType.Universal.Spin.Chevalley.Basic
public import CFSG.Timmesfeld.RankTwo.SimplyLaced

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.LieType
open CFSG.LieType.Universal
open CFSG.Timmesfeld
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem tv_one_zero_eq_lowerSL2 (c : F) : (tv 1 0 c : SL(2, F)) = Spin.lowerSL2 c := by
  apply Subtype.ext
  rw [tv_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Spin.lowerSL2]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.LieType
open CFSG.LieType.Universal
open CFSG.Timmesfeld
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem tv_zero_one_eq_upperSL2 (c : F) : (tv 0 1 c : SL(2, F)) = Spin.upperSL2 c := by
  apply Subtype.ext
  rw [tv_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Spin.upperSL2]

end CFSG.LocalAnalysis.WeakClosure81
