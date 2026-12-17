module

public import Mathlib.GroupTheory.Sylow
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.OddStandard.SmallF3.FritzII

open Subgroup

variable {G : Type} [Group G] [Finite G]

theorem fzr_chain {S H : Subgroup G} (hS : IsPGroup 2 S) (hHS : H ≤ S)
    (hidx : H.relIndex S ≤ 4) :
    ∃ M : Subgroup G, H ≤ M ∧ M ≤ S ∧ M.relIndex S ≤ 2 ∧ H.relIndex M ≤ 2 := by
  by_cases h2 : H.relIndex S ≤ 2
  · exact ⟨S, hHS, le_rfl, by rw [Subgroup.relIndex_self]; norm_num, h2⟩
  · push Not at h2
    have hne : H ≠ S := by
      intro hEq
      rw [hEq, Subgroup.relIndex_self] at h2
      omega
    obtain ⟨M, hHM, hMS, hMrel⟩ := exists_relIndex_two_of_lt hS hHS hne
    refine ⟨M, hHM, hMS, by omega, ?_⟩
    have hmul := Subgroup.relIndex_mul_relIndex H M S hHM hMS
    rw [hMrel] at hmul
    omega

theorem fzr_mul_mem_iff {S M : Subgroup G} (_hMS : M ≤ S) (h : M.relIndex S ≤ 2) {a b : G}
    (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ M ↔ (a ∈ M ↔ b ∈ M) := by
  by_cases h1 : M.relIndex S = 1
  · rw [Subgroup.relIndex_eq_one] at h1
    exact ⟨fun _ => ⟨fun _ => h1 hb, fun _ => h1 ha⟩, fun _ => h1 (S.mul_mem ha hb)⟩
  · have hpos : M.relIndex S ≠ 0 := by
      have : M.IsFiniteRelIndex S :=
        Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr inferInstance
      exact Subgroup.relIndex_ne_zero
    have h2 : M.relIndex S = 2 := by omega
    have hindex : (M.subgroupOf S).index = 2 := h2
    have key := Subgroup.mul_mem_iff_of_index_two (H := M.subgroupOf S) hindex
      (a := (⟨a, ha⟩ : S)) (b := (⟨b, hb⟩ : S))
    exact key

end CFSG.OddStandard.SmallF3.FritzII
