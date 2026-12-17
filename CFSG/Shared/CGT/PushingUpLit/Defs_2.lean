module

public import CFSG.CGT.PushingUpLit.Defs
import CFSG.GroupTheory.LocalCores.PrimeSetCore

namespace CFSG.CGT.PushingUpLit.ThreeFromEight

public theorem oTwoIn_le_pCore_of_isSubnormal {K : Type} [Group K] [Finite K] {X : Subgroup K}
    (hX : X.IsSubnormal) : oTwoIn X ≤ pCore 2 K := by
  have h := CFSG.LocalCores.prime_set_core_subnormal_intersection {q : Nat.Primes | q.val = 2} hX
  rw [← pCore_eq_piCore ↥X 2, ← pCore_eq_piCore K 2] at h
  change Subgroup.map X.subtype (pCore 2 ↥X) ≤ pCore 2 K
  exact h.le.trans inf_le_right

end CFSG.CGT.PushingUpLit.ThreeFromEight
