module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.GroupAction.CardCommute

namespace CFSG

public theorem card_dvd_of_free {P β : Type*} [Group P] [MulAction P β] [Finite P] [Finite β]
    (hfree : ∀ (g : P) (b : β), g • b = b → g = 1) : Nat.card P ∣ Nat.card β := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    MulAction.card_eq_sum_card_group_div_card_stabilizer P β]
  refine Finset.dvd_sum fun ω _ => ?_
  have hstab : Fintype.card (MulAction.stabilizer P ω.out) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨1, fun g => Subtype.ext (hfree g.1 _ g.2)⟩
  rw [hstab, Nat.div_one]

end CFSG
