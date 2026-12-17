module

public import CFSG.LieType.Chevalley.RankOneGaussian
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.ComponentClassification.AS81
open Subgroup
open CFSG.LieType.Chevalley
open Matrix
variable {k : Type} [Field k] [Finite k]

omit [Finite k] in
public theorem center_SL2_eq_bot_of_charTwo [CharP k 2] : center (SL2 k) = ⊥ := by
  rw [eq_bot_iff]
  intro B hB
  obtain ⟨c, hc, hcB⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hB
  have hc1 : c = 1 := CharTwo.sq_injective (by simpa using hc)
  rw [Subgroup.mem_bot]
  ext i j
  rw [← hcB, hc1]
  simp [Matrix.one_apply]

end CFSG.ComponentClassification.AS81
