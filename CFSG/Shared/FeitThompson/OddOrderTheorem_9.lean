module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
import CFSG.FeitThompson.OddOrderTheorem
import CFSG.GroupTheory.CyclicSylowNormalOddComplement

namespace CFSG.ComponentClassification.Asc75T4.RankOne

public theorem isSolvable_of_isCyclic_sylow {X : Type*} [Group X] [Finite X] (P : Sylow 2 X)
    (hP : IsCyclic P) : Group.IsSolvable X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, -, -, ⟨hnormal, hodd, hindex, -⟩, -⟩ := CFSG.cyclic_sylow_normal_odd_complement P hP
  have hs1 : Group.IsSolvable (CFSG.pPrimeCore 2 X) := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd
  have : (CFSG.pPrimeCore 2 X).Normal := hnormal
  have hs2 : Group.IsSolvable (X ⧸ CFSG.pPrimeCore 2 X) := by
    obtain ⟨n, hn⟩ := P.isPGroup.exists_card_eq
    have hq : IsPGroup 2 (X ⧸ CFSG.pPrimeCore 2 X) :=
      IsPGroup.of_card (n := n) (by rw [← Subgroup.index_eq_card, hindex, hn])
    have := hq.isNilpotent
    infer_instance
  exact Group.isSolvable_of_subgroup_quotient (CFSG.pPrimeCore 2 X)

end CFSG.ComponentClassification.Asc75T4.RankOne
