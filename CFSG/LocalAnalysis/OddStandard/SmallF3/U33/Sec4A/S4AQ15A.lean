module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Sec4A.S4AGen
public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Sec4A.S4AL41Defs

public section

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A

open Subgroup
open scoped commutatorElement

section Q15A

variable {G : Type} [Group G] [Finite G]

theorem q15_mem_normalizer_zpowers {ρ g : G} (h : g * ρ * g⁻¹ = ρ⁻¹ ∨ g * ρ * g⁻¹ = ρ) :
    g ∈ normalizer ((zpowers ρ : Subgroup G) : Set G) := by
  refine HigherRank.YamadaG23.y4_mem_normalizer_of_conj_mem ?_
  intro w hw
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  have hmem : g * ρ * g⁻¹ ∈ zpowers ρ := by
    rcases h with h | h
    · rw [h]; exact (zpowers ρ).inv_mem (Subgroup.mem_zpowers ρ)
    · rw [h]; exact Subgroup.mem_zpowers ρ
  rw [(conj_zpow (a := g) (b := ρ) (i := k)).symm]
  exact (zpowers ρ).zpow_mem hmem k

omit [Finite G] in
theorem q15_comm_le_of_sectionIso {C N : Subgroup G} {K : Type} [CommGroup K]
    (e : Sec4SectionIso C N K) : ⁅C, C⁆ ≤ N := by
  obtain ⟨φ, -, hker⟩ := e
  rw [Subgroup.commutator_le]
  intro x hx y hy
  let u : ↥C := ⟨x, hx⟩
  let v : ↥C := ⟨y, hy⟩
  have h1 : φ ⁅u, v⁆ = 1 := by
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm (φ u) (φ v))
  have h2 : ⁅u, v⁆ ∈ φ.ker := MonoidHom.mem_ker.mpr h1
  rw [hker] at h2
  exact Subgroup.mem_subgroupOf.mp h2

end Q15A

end CFSG.OddStandard.SmallF3.HarrisU33.S4A
