module

public import CFSG.RankThree.LocalRank.SolvablePrimeComplementCore
import CFSG.GroupTheory.LocalCores.Fitting

namespace CFSG.RankThree.PartOne.S8
open CFSG
open CFSG.RankThree.LocalRank

public theorem fittingSubgroup_le_pCore_of_theta_eq_bot {Q : Type*} [Group Q] [Finite Q] {p : ℕ}
    (hp : p.Prime) (hθ : aschbacherSolvableCore p Q = ⊥) : fittingSubgroup Q ≤ pCore p Q := by
  rw [LocalCores.fittingSubgroup_eq_iSup_pCore]
  refine iSup_le fun q => ?_
  by_cases hq : (q : ℕ) = p
  · rw [hq]
  · exact ((solvable_prime_complement_core_characterization hp).2.2.2.2.2.2 q
      (Nat.prime_of_mem_primeFactors q.2) hq).trans (hθ ▸ bot_le)

end CFSG.RankThree.PartOne.S8
