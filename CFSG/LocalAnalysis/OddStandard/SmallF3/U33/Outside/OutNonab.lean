module

public import CFSG.GH74.GLS.Bg.TwoGroups.L23Models

public section

namespace CFSG.OddStandard.SmallF3.HarrisU33.Outside

open Subgroup CFSG.GH74.GLS.Bg.TwoGroups CFSG.GH74.GLS.Bg.TwoGroups.L23

private theorem noncomm_UT3c : ∃ a b : UT3 F4c, a * b ≠ b * a := by
  decide +kernel

end CFSG.OddStandard.SmallF3.HarrisU33.Outside
