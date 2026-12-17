module

public import CFSG.GH74.GLS.Basic
import CFSG.GroupTheory.LocalCores.Components
import CFSG.FeitThompson.OddOrderTheorem
import CFSG.Shared.FeitThompson.OddOrderTheorem_7

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG CFSG.GH74.GLS

theorem aor_pCore_isPGroup {G : Type*} [Group G] (p : ℕ) : IsPGroup p (CFSG.pCore p G) := by
  apply Sylow.sSup_of_normal
  · intro N hN
    exact hN.2
  · intro N hN
    exact hN.1

theorem aor_commutator_pPrimePCore_eq_bot {H : Type} [Group H] [Finite H] {I : Subgroup H}
    (hI : IsComponent I) : ⁅pPrimePCore 2 H, I⁆ = ⊥ := by
  have hsol := Stage2.Signalizer.Odd87.l31_solvable_pPrimePCore H
  have h := (CFSG.LocalCores.component_solvable_centralizer hsol
    (Subgroup.Normal.isSubnormal inferInstance)).1 I hI
  rw [Subgroup.commutator_comm]
  exact h

end CFSG.OddStandard.SmallF3.Omega
