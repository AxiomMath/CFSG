module

import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThmQ8Eng182
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.ClassicalInvolution.Asc77.AscSteps182
public import CFSG.ClassicalInvolution.AschTight.Sec6Gen69
public import CFSG.ClassicalInvolution.AschTight.Sec6GenCyc66
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge

public section

set_option linter.unusedSectionVars false

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame

open CFSG CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Disconnected
  CFSG.ClassicalInvolution.Disconnected.AschTight CFSG.ClassicalInvolution.Q3

namespace TwinThmE

section E182

variable {G : Type} [Group G] {Ω : Set (Subgroup G)}

theorem etaAbelian_of_gen [Finite G] (hΩ : HypOmegaGen Ω) : EtaAbelian Ω :=
  fun _S _ hη hinv => (Sec6Gen.eta_abelian_of_cyc66 hΩ (Sec6Gen.cyc66 hΩ) hη hinv).1

end E182

end TwinThmE

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame
