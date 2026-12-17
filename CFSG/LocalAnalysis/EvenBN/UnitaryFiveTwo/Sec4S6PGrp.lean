module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.Rat.Floor

public section

namespace CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.PGrp

open Subgroup

variable {G : Type*} [Group G]

theorem isPGroup_sup_of_le_normalizer [Finite G] {p : ℕ} [Fact p.Prime] {A B : Subgroup G}
    (hA : IsPGroup p ↥A) (hB : IsPGroup p ↥B) (hAB : A ≤ normalizer (B : Set G)) :
    IsPGroup p ↥(A ⊔ B) :=
  IsPGroup.to_sup_of_normal_right' hA hB hAB

end CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.PGrp

end
