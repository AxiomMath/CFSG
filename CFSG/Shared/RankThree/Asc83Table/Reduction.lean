module

public import CFSG.Blueprint.NativeSporadic
import CFSG.RankThree.Asc83Table.Reduction
import CFSG.Sporadic.Mathieu.M23

namespace CFSG.RankThree.Asc83Table.M23
open CFSG.Blueprint
open Subgroup

public theorem factorization_card : (Nat.card NativeSporadic.M23).factorization 3 = 2 := by
  rw [Sporadic.Schreier.m23_card]
  exact factorization_eq_of_eq Nat.prime_three (show 10200960 = 3 ^ 2 * 1133440 by norm_num)
    (by norm_num)

end CFSG.RankThree.Asc83Table.M23
