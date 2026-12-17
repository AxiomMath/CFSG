module

public import CFSG.LieType.Chevalley.RankOneGaussian
public import Mathlib.GroupTheory.IsPerfect
import CFSG.LinearAlgebra.LinearGroups.Perfect

namespace CFSG.ComponentClassification.RankTwoL3Even
open CFSG.LieType.Chevalley
open scoped commutatorElement
variable {F : Type} [Field F] [Finite F] [CharP F 2]

omit [CharP F 2] in
public theorem isPerfect_SL2 (h4 : 4 ≤ Nat.card F) : Group.IsPerfect (SL2 F) := by
  have := Fintype.ofFinite F
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (show 4 ≤ (Finset.univ : Finset F).card by
      rwa [Finset.card_univ, ← Nat.card_eq_fintype_card])
  exact CFSG.LinearGroups.special_linear_dimension_two_perfect ⟨s, hs⟩

end CFSG.ComponentClassification.RankTwoL3Even
