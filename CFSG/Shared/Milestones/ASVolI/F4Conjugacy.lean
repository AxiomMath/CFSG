module

public import CFSG.Milestones.ASVolI.F4Conjugacy
public import CFSG.RankThree.PartOne.KC.SymplecticSubfieldOuter

namespace CFSG.ASVolI
open Matrix
open CFSG.Open
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag

public theorem burnsideF4m_transvectionT₀_eq {K : Type} [Field K] :
    CFSG.RankThree.PartOne.KCSpComm.transvectionT₀ K = burnsideF4gSpInv_xl (1 : K) := by
  apply Subtype.ext
  apply Units.ext
  rw [burnsideF4gSpInv_xl_val]
  exact coe_upperUnipotentSp _

end CFSG.ASVolI
