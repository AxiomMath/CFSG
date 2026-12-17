module

public import Certificates.Certificate712517
public import Certificates.Certificate712518
public import Certificates.Certificate712519
public import Certificates.Certificate712520
public import Certificates.Certificate712521
public import Certificates.Certificate712522
public import Certificates.Certificate712523
public import Certificates.Certificate712524
import Certificates.Kernel.ExcExt.CensusAll
public import CFSG.LocalAnalysis.StandardType.GGQ2InLLeafSel

public section

namespace CFSG.StandardType.GGQ2Frame.ExcRaw

theorem censusCases_excRaw
    (m : Fin 6) : CensusCases (excRaw m) := by
  rw [censusCases_iff_forall]
  fin_cases m
  · exact ExcExtK.censusCasesVx0
  · exact ExcExtK.censusCasesVx1
  · exact ExcExtK.censusCasesVx2
  · exact ExcExtK.censusCasesVx3
  · exact ExcExtK.censusCasesVx4
  · exact ExcExtK.censusCasesVx5

end CFSG.StandardType.GGQ2Frame.ExcRaw

end
