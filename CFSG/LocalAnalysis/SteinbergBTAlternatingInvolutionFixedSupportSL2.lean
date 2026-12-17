module

public import CFSG.Assembly.LowTwoRankDefs

public section

namespace CFSG.LocalAnalysis.SteinbergBT

open Equiv Subgroup

section Perm

variable {Ω : Type*} [DecidableEq Ω]

theorem exists_even_orderOf_eq_four_fin_six :
    ∃ g : Perm (Fin 6), g ^ 4 = 1 ∧ g ^ 2 ≠ 1 ∧ Perm.sign g = 1 :=
  ⟨swap 0 1 * swap 0 2 * swap 0 3 * swap 4 5, by decide, by decide, by decide⟩

end Perm

theorem three_le_card_of_ne {G : Type*} [Group G] [Finite G] (H : Subgroup G) {x y : G}
    (hx : x ∈ H) (hy : y ∈ H) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x ≠ y) : 3 ≤ Nat.card H := by
  by_contra h
  rcases (show Nat.card H ≤ 1 ∨ Nat.card H = 2 by omega) with h1 | h2
  · have : Subsingleton H := Finite.card_le_one_iff_subsingleton.1 h1
    exact hx1 (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 1))
  · obtain ⟨z, -, hz⟩ := (Nat.card_eq_two_iff' (1 : H)).1 h2
    have h1 := hz ⟨x, hx⟩ (fun h => hx1 (congrArg Subtype.val h))
    have h2 := hz ⟨y, hy⟩ (fun h => hy1 (congrArg Subtype.val h))
    exact hxy (congrArg Subtype.val (h1.trans h2.symm))

end CFSG.LocalAnalysis.SteinbergBT
