module

public import CFSG.Quasithin.H13.OverSylowDc
public import CFSG.Quasithin.Vol2.Ch8Sec2L822CovP3
public import Certificates.Certificate7030
import Certificates.Kernel.He7030.Final

public section

namespace CFSG.Quasithin.H13.LocDbl.OverHe

open CFSG.Blueprint CFSG.Sporadic.He CFSG.QuasithinUnique

theorem overSylow2HeCov_holds :
    CFSG.Quasithin.H13.OverSylow2HeCov := by
  intro X S _ hS1024 hSX h5 h9
  have key := no_overgroup_transport (A := CFSG.Blueprint.NativeSporadic.He) (B := ↥J) heEquivJ
    KD.He7030.overSylow_JK
  exact (key X S hS1024 hSX h5 h9).elim

end CFSG.Quasithin.H13.LocDbl.OverHe
