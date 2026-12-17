module

public import CFSG.Quasithin.EmptyFaithful.S153G93DCovLinB
public import CFSG.Quasithin.EmptyFaithful.S153G93DCovLinC
public import CFSG.Quasithin.EmptyFaithful.S153G93DCases
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.Quasithin

namespace S153G93D

namespace CovLin

theorem covSL3_holds : CovSL3 := by
  intro W _ _ J n h
  obtain ⟨K, _, _, hK, hreal⟩ := h
  have : CharP K 2 := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
  exact covOrder3_of_realizes hreal fun v hv => exists_sl3_order_three_fixing hv

theorem covSp4_holds : CovSp4 := by
  intro W _ _ J n h
  obtain ⟨K, _, _, hK, hreal⟩ := h
  have : CharP K 2 := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
  exact covOrder3_of_realizes hreal fun v hv => exists_sp4_order_three_fixing hv

end CovLin

end S153G93D

end CFSG.Quasithin
