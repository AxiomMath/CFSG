module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.Defs
public import Mathlib.GroupTheory.IsSubnormal
import CFSG.Foundations.Basic
import CFSG.GroupTheory.LocalCores.PrimeSetCore

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem thc_le_pCore {p : ℕ} [Fact p.Prime] {S : Subgroup X} (hS : S.IsSubnormal)
    (hp : IsPGroup p S) : S ≤ CFSG.pCore p X := by
  have h := CFSG.LocalCores.prime_set_core_subnormal_intersection {q : Nat.Primes | q.val = p} hS
  rw [← CFSG.pCore_eq_piCore ↥S p, ← CFSG.pCore_eq_piCore X p] at h
  have htop : CFSG.pCore p ↥S = ⊤ :=
    top_unique (le_sSup ⟨inferInstance, hp.of_equiv Subgroup.topEquiv.symm⟩)
  rw [htop, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  exact h.le.trans inf_le_right

end CFSG.LocalAnalysis.RankThreeTheoremC
