module

public import CFSG.Open.AschbacherComponentTypeTheorem5MilestoneDefs
import CFSG.LocalAnalysis.ComponentClassification.OddCore

namespace CFSG.ComponentClassification.AschbacherTheorem5
open CFSG.Open

public theorem oddCore_odd (G : Type*) [Group G] [Finite G] :
    Odd (Nat.card (aschbacherThm5OddCore G)) := OddCore.odd_card G

end CFSG.ComponentClassification.AschbacherTheorem5
