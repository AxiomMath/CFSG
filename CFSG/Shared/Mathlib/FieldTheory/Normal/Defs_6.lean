module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Torsor.Defs
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.NormNum.Prime

namespace CFSG

public theorem card_comap_mk_eq_mul {X : Type*} [Group X] [Finite X] (N : Subgroup X) [N.Normal]
    (U : Subgroup (X ⧸ N)) :
    Nat.card (U.comap (QuotientGroup.mk' N)) = Nat.card N * Nat.card U := by
  have h1 := Subgroup.card_mul_index (U.comap (QuotientGroup.mk' N))
  rw [Subgroup.index_comap_of_surjective U (QuotientGroup.mk'_surjective N)] at h1
  have h2 := Subgroup.card_mul_index U
  have h3 := Subgroup.card_mul_index N
  have hU0 : U.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hU0)
  rw [h1, ← h3, Subgroup.index_eq_card, ← h2]
  ring

end CFSG

namespace CFSG

public theorem card_comap_mk {X : Type*} [Group X] [Finite X] (Z : Subgroup X) [Z.Normal]
    (T : Subgroup (X ⧸ Z)) :
    Nat.card ↥(T.comap (QuotientGroup.mk' Z)) = Nat.card T * Nat.card Z := by
  have hq : Function.Surjective (QuotientGroup.mk' Z) := QuotientGroup.mk'_surjective Z
  have h1 := Subgroup.card_mul_index (T.comap (QuotientGroup.mk' Z))
  have h2 := Subgroup.card_mul_index T
  have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
  rw [Subgroup.index_comap_of_surjective _ hq] at h1
  have hpos : 0 < T.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have : Nat.card ↥(T.comap (QuotientGroup.mk' Z)) * T.index = (Nat.card T * Nat.card Z) * T.index := by
    rw [h1, h3, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos this

end CFSG
