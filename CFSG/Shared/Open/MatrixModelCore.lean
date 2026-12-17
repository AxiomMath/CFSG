module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.Open.MatrixModelCore
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.II.theorem_6_13

namespace CFSG.Quasithin.H13.Sec1214Orders
open Matrix

public theorem isSimpleGroup_SL3_three : IsSimpleGroup (SpecialLinearGroup (Fin 3) (ZMod 3)) := by
  have hs := CFSG.BenderSuzuki.External.huppert_II_6_13 (K := ZMod 3) 3 (by norm_num)
    (Or.inl (by norm_num)) (Or.inl (by norm_num))
  exact ((QuotientGroup.quotientMulEquivOfEq center_SL3_three).trans
    QuotientGroup.quotientBot).symm.isSimpleGroup

end CFSG.Quasithin.H13.Sec1214Orders
