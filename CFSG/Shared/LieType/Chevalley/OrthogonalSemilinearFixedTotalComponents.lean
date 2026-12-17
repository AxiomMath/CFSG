module

public import CFSG.LieType.Chevalley.OrthogonalSemilinearFixedCells
import CFSG.LieType.AlgebraicGroups.RationalCentralizerCocycleComponents
import CFSG.LieType.Chevalley.OrthogonalSemilinearFixedTotalComponents
import CFSG.LocalAnalysis.ComponentClassification.SolvablePrimeCoreLayerLift

namespace CFSG.ClassicalInvolution.ModelFacts
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.AlgebraicGroups
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.Chevalley.OrthogonalSemilinearFixedRootDatum
open scoped MatrixGroups commutatorElement
variable {τ : Tag} {p₀ : ℕ} [Fact p₀.Prime] {k : Type} [Field k] [CharP k p₀] [IsAlgClosed k] (D : OrthogonalSemilinearFixedRootDatum τ p₀ k)

public theorem eq_orbitGroupC_of_isPComponent_fixedGroup {J₀ : Subgroup (adjointGroup τ k)}
    (hle : J₀ ≤ D.fixedGroup) (hJ₀ : CFSG.IsPComponent 2 (J₀.subgroupOf D.fixedGroup)) :
    J₀ = D.orbitGroupC ∧ CFSG.IsQuasisimple D.orbitGroup := by
  have := D.finite_fixedGroup
  obtain ⟨hN, hS⟩ := normal_isSolvable_subgroupOf (A := D.orbitGroupC) (B := D.fixedGroup)
    (fun x hx a ha => by
      have h1 := D.orbitGroupC_normal.conj_mem ⟨a, D.orbitGroupC_le_fixedGroup ha⟩
        (Subgroup.mem_subgroupOf.2 ha) ⟨x, hx⟩
      exact Subgroup.mem_subgroupOf.1 h1)
    (fun x hx y hy => D.commutator_fixedGroup_le (Subgroup.commutator_mem_commutator hx hy))
  obtain ⟨hJN, hJ₀N⟩ := (isPComponent_subgroupOf_iff_of_isSolvable D.orbitGroupC_le_fixedGroup 2
    Nat.prime_two J₀).1 ⟨hle, hJ₀⟩
  have hequiv : ↥D.orbitGroupC ≃* ↥D.orbitGroup :=
    (Subgroup.subgroupOfEquivOfLe D.orbitGroupC_le_fixedGroup).symm.trans D.orbitGroupEquiv
  rcases D.isQuasisimple_or_isSolvable with hq | hs
  · have hqN : CFSG.IsQuasisimple ↥D.orbitGroupC := (isQuasisimple_congr hequiv).2 hq
    exact ⟨le_antisymm hJN (Subgroup.subgroupOf_eq_top.1
      (eq_top_of_isPComponent_of_isQuasisimple hqN hJ₀N)), hq⟩
  · exfalso
    have : Group.IsSolvable ↥D.orbitGroupC := by
      have := hs
      exact Group.isSolvable_of_surjective (f := hequiv.symm.toMonoidHom) hequiv.symm.surjective
    exact CFSG.ComponentClassification.CatalogueBGeneralLinear.no_pComponent_of_solvable 2 _ hJ₀N

end CFSG.ClassicalInvolution.ModelFacts
