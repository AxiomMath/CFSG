module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM22Orb
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM23Data

namespace CFSG.QuasithinUnique.Vol2Native.L239.M23Insp
open scoped Pointwise
open CFSG.Blueprint
set_option maxRecDepth 100000
set_option Elab.async false

public theorem chk_H_reach :
    Reach data.gens data.B₀ data.H data.hp data.hl := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M23Insp
