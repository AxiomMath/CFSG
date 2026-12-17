module

public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoHS.Le4.SAFyWrFact

public section

open CFSG.EvenSporadicStandard.TwoHS

namespace Certificates

theorem wrClassFact : WrClassFact := by
  decide +kernel

end Certificates
