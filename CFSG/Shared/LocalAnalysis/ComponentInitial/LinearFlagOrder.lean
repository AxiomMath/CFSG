module

public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagData
public import Mathlib.Algebra.Field.ZMod
import CFSG.LocalAnalysis.ComponentInitial.LinearFlagOrder

namespace CFSG.Quasithin.H13.L52Par
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag

public theorem card_U : Nat.card (unitriangular 5 (ZMod 2)) = 1024 := by
  rw [card_unitriangular, Nat.card_zmod]
  norm_num

end CFSG.Quasithin.H13.L52Par
