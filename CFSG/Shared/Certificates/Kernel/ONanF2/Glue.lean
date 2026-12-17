module

public import Certificates.Data.ONanF2Facts
import Certificates.Kernel.ONanF2.Glue

namespace CFSG.KC.ONanF2.Glue
open CFSG.KC.ONanF2
open CFSG.OddStandard.ONanRec.F2 hiding enc

public theorem f2Check_true : f2Check = true := by
  simp only [f2Check, decide_eq_true factCentre_holds, decide_eq_true factClasses_holds,
    decide_eq_true factNonV_holds, decide_eq_true factSub_holds, decide_eq_true factMax_holds,
    decide_eq_true factQR_holds, decide_eq_true factCent_holds, decide_eq_true factDerived_holds,
    decide_eq_true factOrders_holds, decide_eq_true factCV_holds, decide_eq_true factW_holds,
    Bool.and_self]

end CFSG.KC.ONanF2.Glue
