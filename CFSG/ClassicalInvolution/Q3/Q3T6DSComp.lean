module

public import CFSG.ClassicalInvolution.Q3.Q3T6DHexA

public section

set_option linter.unusedSectionVars false

namespace CFSG.ClassicalInvolution.Q3.Q3T6D

open CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Asc77.T3
  CFSG.ClassicalInvolution.Asc77.T3CII CFSG.ClassicalInvolution.Disconnected
  CFSG.ClassicalInvolution.Disconnected.AschTight CFSG.ClassicalInvolution.Uniform
  CFSG.ClassicalInvolution.Balance
open scoped commutatorElement

section Comp

variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

theorem isSolvable_member3 (hΩ : HypOmegaModU (.sl2 3 1) Ω) {M : Subgroup G} (hM : M ∈ Ω) :
    Group.IsSolvable ↥M := by
  obtain ⟨w, hw⟩ := hΩ.classical M hM
  have hq := Q3T6.isSolvable_oddCoreQuotient_of_isClassicalMember3
    (hw.toQ3 (by norm_num : (3 : ℕ) ^ 1 = 3))
  have ho : Group.IsSolvable ↥(classicalInvolutionOddCore ↥M) :=
    CFSG.FeitThompson.isSolvable_of_odd_natCard _ (CFSG.ComponentClassification.OddCore.odd_card ↥M)
  exact Group.isSolvable_of_ker_le_range (classicalInvolutionOddCore ↥M).subtype
    (QuotientGroup.mk' (classicalInvolutionOddCore ↥M))
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])



namespace Std20Three

variable {K K' J : Subgroup G} {S : Sylow 2 G} {R R' W V : Subgroup G} {z t : G}

theorem commutator_component_modOdd3 (d : Std20Three K K' J S R R' W V z t)
    {M : Subgroup G} (hM : M ∈ CoreAssembly.conjClass K) (hzM : IsUniqueInvolution M z)
    {L : Subgroup (OddQuot z)} (hL : CFSG.IsComponent L) : ⁅L, modOdd z M⁆ = ⊥ := by
  have hsubC : IsSubnormal M (Subgroup.centralizer ({z} : Set G)) :=
    Q3CL.ClassicalClause.isSubnormal_of_uniqueInvolution d.late_cls hM hzM
  have hMC : M ≤ Subgroup.centralizer ({z} : Set G) := IsSubnormal.le hsubC
  have hsolv : Group.IsSolvable ↥(modOdd z M) :=
    Q3T7P24.isSolvable_modOdd_of_solvable hMC (isSolvable_member3 d.hyp hM)
  rcases CFSG.LocalCores.component_subnormal_subgroup hL (Q3T7P24.isSubnormal_modOdd_of_subnormal hsubC) with h | h
  · exfalso
    have : Group.IsSolvable ↥L :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h)
    have : Nontrivial ↥L := CFSG.LocalCores.isQuasisimple_nontrivial hL.1
    have : Group.IsPerfect ↥L := hL.1.1
    exact Group.IsPerfect.not_isSolvable ↥L inferInstance
  · exact h

end Std20Three

end Comp

end CFSG.ClassicalInvolution.Q3.Q3T6D
