module

public import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.L2_5_19HSAutNodesCheckInputs
public import CFSG.Sporadic.SmallOddCore.HSLocalCheckInputs

namespace CFSG.KD.HS3850
open CFSG.Sporadic.Th.Native
open CFSG.Sporadic.SmallOddCore
open CFSG.Sporadic.SmallOddCore.Native
open CFSG.PSL3Four.Native
set_option maxRecDepth 400000

public theorem c1Tabs_eq : hsC1Tabs = CFSG.QuasithinUnique.Id2519.HSAut.gensA0 := by
  unfold hsC1Tabs CFSG.QuasithinUnique.Id2519.HSAut.gensA0
  apply Array.ext (by simp)
  intro i h1 _
  have hi : i < 2 := by simpa using h1
  interval_cases i <;> simp

end CFSG.KD.HS3850
