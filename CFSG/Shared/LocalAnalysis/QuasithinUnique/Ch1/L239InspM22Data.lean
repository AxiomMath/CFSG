module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM22Data
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM22Orb

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp
open scoped Pointwise
open CFSG.Blueprint
set_option maxRecDepth 100000
set_option Elab.async false

public theorem chk_H_closed :
    ClosedUnder data.gens data.H := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_R₂_sub :
    AllMem data.R₂ (fun B => B ∈ data.H) := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp
open scoped Pointwise
open CFSG.Blueprint
set_option maxRecDepth 100000
set_option Elab.async false

public theorem chk_R₁_reach :
    Reach data.ks data.r₁ data.R₁ data.p₁ data.l₁ := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp
open scoped Pointwise
open CFSG.Blueprint
set_option maxRecDepth 100000
set_option Elab.async false

public theorem chk_R₂_reach :
    Reach data.ks data.r₂ data.R₂ data.p₂ data.l₂ := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_T_reach :
    Reach data.ks data.t₀ data.T data.tp data.tl := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_lev₁ :
    AllMem data.H
        (fun B => B ≠ data.B₀ → (B ∈ data.R₁ ↔ (B ∩ data.B₀).card = data.c₁)) := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_cover :
    AllMem data.H (fun B => B ≠ data.B₀ → B ∈ data.R₁ ∨ B ∈ data.R₂) := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp
open scoped Pointwise
open CFSG.Blueprint
set_option maxRecDepth 100000
set_option Elab.async false

public theorem chk_H_reach :
    Reach data.gens data.B₀ data.H data.hp data.hl := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_R₁_sub :
    AllMem data.R₁ (fun B => B ∈ data.H) := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

public theorem chk_lev₂ :
    AllMem data.H
        (fun B => B ≠ data.B₀ → (B ∈ data.R₂ ↔ (B ∩ data.B₀).card = data.c₂)) := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp
open scoped Pointwise
open CFSG.Blueprint
set_option maxRecDepth 100000
set_option Elab.async false

public theorem chk_delta :
    AllMem data.H (fun B => delta • B ∈ data.H) := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp
