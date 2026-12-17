module

public import CFSG.LocalAnalysis.OddStandard.Solomon75Sec3Defs
import CFSG.GH74.GLS.AssemblyComponents
import CFSG.LocalAnalysis.OddStandard.Solomon75Sec6Equiv

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement

public theorem sk_core_K0_le {X : Type} [Group X] [Finite X] {n : ℕ} {t : X} :
    pPrimeCoreOf 2 (K0 X n (cen t)) ≤ oddCoreOf (cen t) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : K0 X n (cen t) ≤ cen t := sSup_le fun _ hA => by
    obtain ⟨⟨u, hu⟩, -⟩ := hA
    exact hu.2.2.1.1
  exact CFSG.GH74.GLS.pPrimeCoreOf_le_of_normal 2 hle
    ((normal_subgroupOf_iff_le_normalizer hle).mpr (K0_cen_normal n t))

end CFSG.OddStandard.Solomon75
