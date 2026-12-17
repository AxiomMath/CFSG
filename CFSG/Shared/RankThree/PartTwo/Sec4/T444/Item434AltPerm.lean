module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.RankThree.PartTwo.Sec4.T444.Item434AltPerm

namespace CFSG.RankThree.PartTwo.Sec8.Item812Res5
open Equiv
open Equiv.Perm
open Subgroup
open CFSG.RankThree.PartTwo.Sec4.Item434AltPerm

public theorem factorization_card_A9 : (Nat.card (alternatingGroup (Fin 9))).factorization 3 = 4 := by
  rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin,
    show (Nat.factorial 9) / 2 = 3 ^ 4 * 2240 by decide,
    factorization_three_pow_mul 4 (by norm_num)]

end CFSG.RankThree.PartTwo.Sec8.Item812Res5
