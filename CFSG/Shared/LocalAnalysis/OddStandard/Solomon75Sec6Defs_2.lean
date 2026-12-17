module

public import CFSG.LocalAnalysis.OddStandard.Solomon75Sec6Defs
import CFSG.LocalAnalysis.OddStandard.Solomon75Sec3Reduce

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem ctl_K_le_normalizer {n : ℕ} {H J : Subgroup X} (hJ : Sec6KComp X n H J) :
    Sec6K X n H ≤ normalizer (J : Set X) :=
  ctl_sSup_le_normalizer (S := {L | Sec6KComp X n H L}) (ctl_isPCompIn hJ)
    (fun _ hL => ctl_isPCompIn hL)

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem ctl_oddCoreOf_le_K {n : ℕ} {t : X} {L : Subgroup X}
    (hL : Sec6KComp X n (cen t) L) : pPrimeCoreOf 2 L ≤ oddCoreOf (Sec6K X n (cen t)) := by
  have hLpc := ctl_isPCompIn hL
  have hLK : L ≤ Sec6K X n (cen t) := le_sSup hL
  have hKt : Sec6K X n (cen t) ≤ cen t := cn_K_le n t
  refine pPrimeCoreOf_le_oddCoreOf hLK ?_
  have h1 : L.subgroupOf (Sec6K X n (cen t)) =
      (L.subgroupOf (cen t)).comap (Subgroup.inclusion hKt) := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.coe_inclusion]
  rw [h1]
  exact (isPComponent_two_iff.1 hLpc.2).1.comap _

end CFSG.OddStandard.Solomon75
