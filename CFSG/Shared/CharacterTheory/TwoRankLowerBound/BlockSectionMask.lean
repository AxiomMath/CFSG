module

public import CFSG.CharacterTheory.TwoRankLowerBound.BlockSectionMask
import CFSG.Mathlib.GroupTheory.OrderOfElement

namespace CFSG.Semidihedral.Principal
open scoped BigOperators Classical
open CFSG.TwoRankLowerBound.Helpers

public theorem primeRegular_primeSectionUnion {G : Type*} [Group G] (p : ℕ) :
    primeSectionUnion p {x : G | Nat.Coprime p (orderOf x)} := by
  intro a a' b b' e e' ha ha' hb hb' hab ha'b' hconj
  change Nat.Coprime p (orderOf (a * b)) ↔ Nat.Coprime p (orderOf (a' * b'))
  rw [primary_regular_coprime_iff a b e ha hb hab,
    primary_regular_coprime_iff a' b' e' ha' hb' ha'b']
  constructor
  · rintro rfl
    exact isConj_one_right.mp hconj
  · rintro rfl
    exact isConj_one_left.mp hconj

end CFSG.Semidihedral.Principal
