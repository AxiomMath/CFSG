module

public import CFSG.GH74.KGroups.FieldGF
public import CFSG.Open.StatedDefs
import CFSG.Open.StatedAPI

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.GH74.KGroups
open CFSG.Open
open CFSG.Quasithin
open scoped Matrix

public theorem s16h_det_mem_statedSL (γ : ↥(StatedSL 2 GF4)) :
    (((γ : Matrix.GeneralLinearGroup (Fin 2) GF4)) : Matrix (Fin 2) (Fin 2) GF4).det = 1 :=
  CFSG.Open.StatedAPI.det_of_mem_statedSL γ.2

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
