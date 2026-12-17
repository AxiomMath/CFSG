module

public import CFSG.ClassicalInvolution.Asc77.HypOmegaDefs
import CFSG.ClassicalInvolution.AschTight.E2StarTargets
import CFSG.ClassicalInvolution.AschTight.Hall196Syl

namespace CFSG.ClassicalInvolution.Disconnected.AschTight.Hall196
open CFSG.Open
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Disconnected.AschTight
variable {G : Type} [Group G] [Finite G]

public theorem oddCoreOf_le_of_le_normalizer {M H : Subgroup G} (hMH : M ≤ H)
    (hHM : H ≤ Subgroup.normalizer (M : Set G)) : oddCoreOf M ≤ oddCoreOf H := by
  have hOH : oddCoreOf M ≤ H := (oddCoreOf_le_self M).trans hMH
  have hn : ((oddCoreOf M).subgroupOf H).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hOH]
    intro h hh
    exact AschTight.mem_normalizer_oddCoreOf_of_mem_normalizer (hHM hh)
  have hodd : Odd (Nat.card ↥((oddCoreOf M).subgroupOf H)) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hOH).toEquiv]
    exact oddCoreOf_odd_natCard M
  have h1 := le_classicalInvolutionOddCore hodd
  intro x hx
  exact ⟨⟨x, hOH hx⟩, h1 (Subgroup.mem_subgroupOf.mpr hx), rfl⟩

end CFSG.ClassicalInvolution.Disconnected.AschTight.Hall196
