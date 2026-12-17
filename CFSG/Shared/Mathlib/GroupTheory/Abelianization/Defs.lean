module

public import Mathlib.GroupTheory.Abelianization.Defs

namespace CFSG.Quasithin.H13.A5
open scoped commutatorElement
variable {Y : Type*} [Group Y]

public theorem abel_of_eq_one_iff {a : Y} : Group.Abelianization.of a = 1 ↔ a ∈ commutator Y :=
  QuotientGroup.eq_one_iff a

end CFSG.Quasithin.H13.A5

namespace CFSG.Quasithin.H13.A5
open scoped commutatorElement
variable {Y : Type*} [Group Y]

public theorem abel_of_eq_iff {a b : Y} :
    Group.Abelianization.of a = Group.Abelianization.of b ↔ a⁻¹ * b ∈ commutator Y :=
  QuotientGroup.eq

end CFSG.Quasithin.H13.A5

namespace CFSG.RankThree.Literature.FSmith
open Subgroup
open scoped commutatorElement
variable {Q : Type*} [Group Q]

public theorem exists_ofMul_of (v : Additive (Group.Abelianization Q)) :
    ∃ q : Q, Additive.ofMul (Group.Abelianization.of q) = v := by
  obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
  exact ⟨q, hq⟩

end CFSG.RankThree.Literature.FSmith
