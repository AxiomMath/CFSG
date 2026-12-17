module

public import Certificates.Data.RouteP.M24Defect

namespace CFSG.EvenSporadicStandard.TwoFi22.DS81.RouteP
open Certificates.RouteP.M24Defect

public theorem relWords_letters : ∀ w ∈ relWords, ∀ l ∈ w, l.1 < 2 := by decide

end CFSG.EvenSporadicStandard.TwoFi22.DS81.RouteP
