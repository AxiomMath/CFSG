module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Basic
public import CFSG.Quasithin.Background.A1bPGroups

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.LocalAnalysis.UniquenessCase.PartTwo CFSG.Quasithin CFSG.Open Subgroup
open scoped commutatorElement

variable {W : Type} [CommGroup W] [Finite W]

theorem w16g_isElemAbelianOfRank_one_of_card {p : ℕ} (hp : p.Prime) {X : Type*} [Group X]
    [Finite X] (hcard : Nat.card X = p) : IsElemAbelianOfRank p 1 X := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨mulEquivOfPrimeCardEq hcard ?_⟩
  simp [Nat.card_eq_fintype_card]

theorem w16g_isElemAbelianOfRank_one_iff {p : ℕ} (hp : p.Prime) {X : Type*} [Group X]
    [Finite X] : IsElemAbelianOfRank p 1 X ↔ Nat.card X = p := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨e⟩
    rw [Nat.card_congr e.toEquiv]
    simp [Nat.card_eq_fintype_card]
  · exact w16g_isElemAbelianOfRank_one_of_card hp

end CFSG.LocalAnalysis.WeakClosure81
