module

public import CFSG.RankThree.S4Free.Basic
import CFSG.GroupTheory.LocalCores.PrimeSetCore
import Mathlib.Algebra.Torsor.Defs

namespace CFSG.RankThree.S4Free.Stell

public theorem oTwo_isPGroup (X : Type*) [Group X] [Finite X] : IsPGroup 2 (oTwo X) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hπ := CFSG.LocalCores.piCore_isPiSubgroup (G := X)
    ({⟨2, Nat.prime_two⟩} : Set Nat.Primes)
  rw [IsPGroup.iff_card]
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {d} hd hdN => ?_⟩
  have := hπ ⟨d, hd⟩ hdN
  simpa using congrArg Subtype.val (Set.mem_singleton_iff.mp this)

end CFSG.RankThree.S4Free.Stell
