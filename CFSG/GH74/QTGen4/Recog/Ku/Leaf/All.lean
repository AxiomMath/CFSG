module

public import CFSG.GH74.QTGen4.Recog.Ku.Main
public import CFSG.GH74.QTGen4.Recog.Ku.Leaf.IsMulCommutativeKuA
public import CFSG.GH74.QTGen4.Recog.Ku.Leaf.HInfCentralizerKuA
public import CFSG.GH74.QTGen4.Recog.Ku.Leaf.EqKuAOfElemAbelian
public import CFSG.GH74.QTGen4.Recog.Ku.Leaf.KuV2LeKuW
public import CFSG.GH74.QTGen4.Recog.Ku.Leaf.ExistsA6Model
public import CFSG.GH74.QTGen4.Recog.Ku.Leaf.ExistsIsParabolicL1
public import CFSG.GH74.QTGen4.Recog.Ku.Leaf.OTwoUpperInfL2
public import CFSG.GH74.QTGen4.Recog.Ku.Leaf.KuNEqL2DoubleCoset
public import CFSG.GH74.QTGen4.Recog.Ku.Leaf.ExistsY2TJ
public import CFSG.GH74.QTGen4.Recog.Ku.Leaf.KuCloseHolds

public section

namespace CFSG.GH74.QTGen4.Ku

open CFSG.Quasithin.H13

instance : KuLeaf LeafCardKuA := ⟨leafCardKuA⟩
instance : KuLeaf LeafIsMulCommutativeKuA := ⟨leafIsMulCommutativeKuA⟩
instance : KuLeaf LeafTInfCentralizerKuWLeKuA := ⟨leafTInfCentralizerKuWLeKuA⟩
instance : KuLeaf LeafHInfCentralizerKuA := ⟨leafHInfCentralizerKuA inferInstance⟩
instance : KuLeaf LeafEqKuAOfElemAbelian := ⟨leafEqKuAOfElemAbelian⟩
instance : KuLeaf LeafKuV2LeKuW := ⟨leafKuV2LeKuW inferInstance⟩
instance : KuLeaf LeafExistsA6Model := ⟨leafExistsA6Model inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : KuLeaf LeafExistsIsParabolicL1 := ⟨leafExistsIsParabolicL1 inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : KuLeaf LeafOTwoUpperInfL2 := ⟨leafOTwoUpperInfL2 inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : KuLeaf LeafCardOTwoUpperInfL2 := ⟨leafCardOTwoUpperInfL2 inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : KuLeaf LeafKuNEqL2DoubleCoset := ⟨leafKuNEqL2DoubleCoset inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : KuLeaf LeafExistsY2TJ := ⟨leafExistsY2TJ inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩

theorem stmtKuM22_F4_holds :
    StmtKuM22_F4 := by
  have hCard : KuLeaf LeafCardKuA := ⟨leafCardKuA⟩
  have hComm : KuLeaf LeafIsMulCommutativeKuA := ⟨leafIsMulCommutativeKuA⟩
  have hTC : KuLeaf LeafTInfCentralizerKuWLeKuA := ⟨leafTInfCentralizerKuWLeKuA⟩
  have hHC : KuLeaf LeafHInfCentralizerKuA := ⟨leafHInfCentralizerKuA hComm⟩
  have hEq : KuLeaf LeafEqKuAOfElemAbelian := ⟨leafEqKuAOfElemAbelian⟩
  have hV2W : KuLeaf LeafKuV2LeKuW := ⟨leafKuV2LeKuW hEq⟩
  have hPar : KuLeaf LeafExistsIsParabolicL1 :=
    ⟨leafExistsIsParabolicL1 hCard hComm hEq hTC hV2W⟩
  have hL2 : KuLeaf LeafOTwoUpperInfL2 := ⟨leafOTwoUpperInfL2 hCard hComm hEq hTC hV2W⟩
  have hL2c : KuLeaf LeafCardOTwoUpperInfL2 :=
    ⟨leafCardOTwoUpperInfL2 hCard hComm hEq hTC hV2W⟩
  have hDC : KuLeaf LeafKuNEqL2DoubleCoset :=
    ⟨leafKuNEqL2DoubleCoset hCard hComm hEq hTC hV2W⟩
  have hA6 : KuLeaf LeafExistsA6Model :=
    ⟨leafExistsA6Model hCard hComm hHC hEq hTC hV2W⟩
  have hY2 : KuLeaf LeafExistsY2TJ :=
    ⟨leafExistsY2TJ hCard hComm hHC hEq hTC hV2W⟩
  have hClose : KuLeaf LeafKuCloseHolds :=
    ⟨leafKuCloseHolds hCard hComm hHC hEq hTC hV2W hPar hDC hY2⟩
  exact stmtKuM22_F4_of_leaves hCard.holds hComm.holds hHC.holds hEq.holds hTC.holds
    hV2W.holds hPar.holds hL2.holds hL2c.holds hDC.holds hA6.holds hClose.holds

end CFSG.GH74.QTGen4.Ku
