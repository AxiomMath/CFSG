module

public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.N3SplitMinusW
public import CFSG.Certificates.Kernel.O8MaskProved

public section

namespace CFSG.KC.O8

open CFSG.EvenSmallLie.OmegaEight.Stage2 CFSG.EvenSmallLie.OmegaEight.N3Split

theorem burnCountL_eqM {SW : List ℕ} (hSW : SW = swarK) (E : Enum) (s : ℕ) :
    burnCountL E s = ((List.range E.keys.size).map fun i =>
      if mulK (E.keys.getD i 0) s = mulK s (E.keys.getD i 0) then
        popcM SW (fixMaskW SW s &&& fixMaskW SW (E.keys.getD i 0)) else 0).sum := by
  simp only [burnCountL, CFSG.KC.O8.fixBoth_eqM_proved hSW]

end CFSG.KC.O8
