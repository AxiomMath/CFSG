module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.Solvable

public section

open scoped commutatorElement

namespace CFSG.HardMathSupport.Dickson.Sec6.I923.TriD4A2

theorem exists_residual (G : Type*) [Group G] [Finite G] :
    ∃ S : Subgroup G, ∃ _ : S.Normal, ⁅S, S⁆ = S ∧ Group.IsSolvable (G ⧸ S) := by
  obtain ⟨n, hn⟩ := exists_derivedSeries_succ_eq G
  have := Subgroup.derivedSeries_normal G n
  refine ⟨Subgroup.derivedSeries G n, this, hn, ?_⟩
  refine ⟨⟨n, ?_⟩⟩
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective (Subgroup.derivedSeries G n)) n]
  simp

theorem perfect_le_of_solvable_quotient {G : Type*} [Group G] {E : Subgroup G} (hE : ⁅E, E⁆ = E)
    (N : Subgroup G) [N.Normal] (hN : Group.IsSolvable (G ⧸ N)) : E ≤ N := by
  obtain ⟨n, hn⟩ := hN.solvable
  have h1 := le_derivedSeries hE n
  have h2 : (Subgroup.derivedSeries G n).map (QuotientGroup.mk' N) = ⊥ := by
    rw [Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N) n]
    exact hn
  intro x hx
  have : (QuotientGroup.mk' N) x ∈ (Subgroup.derivedSeries G n).map (QuotientGroup.mk' N) :=
    Subgroup.mem_map_of_mem _ (h1 hx)
  rw [h2, Subgroup.mem_bot] at this
  exact (QuotientGroup.eq_one_iff x).1 this

end CFSG.HardMathSupport.Dickson.Sec6.I923.TriD4A2
