module

public import CFSG.RankThree.PGroups.SolvableTrivialComplementCore
import CFSG.GroupTheory.Fitting.LayerTopBot

public section

namespace CFSG.RankThree.PGroups

open Subgroup

theorem solvable_fitting_self_centralizing (U : Type*) [Group U] [Finite U]
    [Group.IsSolvable U] : centralizer (fittingSubgroup U : Set U) ≤ fittingSubgroup U := by
  rw [← WholeGroup.generalizedFitting_eq_fittingSubgroup_of_isSolvable]
  exact centralizer_generalizedFitting_le U

end CFSG.RankThree.PGroups

end

namespace CFSG.RankThree.PartOne

public theorem exists_prime_pCore_not_commuting {X : Type} [Group X] [Finite X] {L O : Subgroup X}
    (hOL : O ≤ L) (hOs : Group.IsSolvable O) (h : ⁅L, O⁆ ≠ ⊥) :
    ∃ q : ℕ, q.Prime ∧ ⁅L, inSubgroup (pCore q) O⁆ ≠ ⊥ := by
  by_contra hcon
  push Not at hcon
  apply h
  have hF : (fittingSubgroup O).map O.subtype ≤ Subgroup.centralizer (L : Set X) := by
    rw [fitting_eq_sup_pCore O, Subgroup.map_iSup]
    refine iSup_le fun p => ?_
    have h1 := hcon p.1.1 (Nat.prime_of_mem_primeFactors p.1.2)
    rw [Subgroup.commutator_comm, Subgroup.commutator_eq_bot_iff_le_centralizer] at h1
    exact h1
  rw [Subgroup.commutator_comm, Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro x hx
  have hxO : (⟨x, hx⟩ : O) ∈ Subgroup.centralizer (fittingSubgroup O : Set O) := by
    rw [Subgroup.mem_centralizer_iff]
    intro f hf
    have hfL := hF (Subgroup.mem_map_of_mem O.subtype hf)
    have := Subgroup.mem_centralizer_iff.mp hfL x (hOL hx)
    exact Subtype.ext this.symm
  have hxF := CFSG.RankThree.PGroups.solvable_fitting_self_centralizing O hxO
  exact hF (Subgroup.mem_map_of_mem O.subtype hxF)

end CFSG.RankThree.PartOne
