module

public import CFSG.LocalAnalysis.ComponentClassification.AS81Sec3B0SuzTests

namespace CFSG.KC.SuzI301Lin
open CFSG.ComponentClassification.AS81.SuzB0

public theorem act_lt : ∀ k < 10, ∀ i < 6, (act k i).1 < 64 := by decide

end CFSG.KC.SuzI301Lin
