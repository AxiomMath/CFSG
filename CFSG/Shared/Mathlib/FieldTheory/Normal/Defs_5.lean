module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Torsor.Defs
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.Tactic.NormNum.Prime

namespace CFSG
variable {Q : Type} [Group Q]

set_option linter.unusedSectionVars false in
public theorem card_ge_two_mul_of_lt [Finite Q] {H K : Subgroup Q} (hHK : H ≤ K) {w : Q} (hw : w ∈ K)
    (hwH : w ∉ H) : 2 * Nat.card H ≤ Nat.card K := by
  have hlt : H < K := lt_of_le_of_ne hHK (fun h => hwH (h ▸ hw))
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hHK
  have h1 := Subgroup.card_lt_of_lt hlt
  have hpos : 0 < Nat.card H := Nat.card_pos
  rw [hk] at h1 ⊢
  rcases k with _ | _ | k
  · simp at h1
  · simp at h1
  · nlinarith

end CFSG
