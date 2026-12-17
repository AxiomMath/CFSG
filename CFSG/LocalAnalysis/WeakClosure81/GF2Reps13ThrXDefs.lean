module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Basic
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs12d

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.LocalAnalysis.UniquenessCase.PartTwo CFSG.Quasithin CFSG.Open Subgroup
open scoped commutatorElement

variable {W : Type} [CommGroup W]

@[expose] def s13IsoSum (X : Subgroup (MulAut W)) (U₀ : Subgroup W) : Subgroup W :=
  ⨆ (V₁ : Subgroup W) (_ : IsIrrOn X V₁ ⊥ ∧ SecIsoOn X V₁ ⊥ U₀ ⊥), V₁

@[expose] def s13IsoComps (X : Subgroup (MulAut W)) : Set (Subgroup W) :=
  {U | ∃ U₀ : Subgroup W, IsIrrOn X U₀ ⊥ ∧ commSub U₀ X ≠ ⊥ ∧ U = s13IsoSum X U₀}

@[expose] def s13KerOn (X : Subgroup (MulAut W)) (U : Subgroup W) : Subgroup (MulAut W) :=
  X ⊓ centSub U

@[expose] def s13Supp (X L : Subgroup (MulAut W)) : Set (Subgroup W) :=
  {U | U ∈ s13IsoComps X ∧ commSub U L ≠ ⊥}

end CFSG.LocalAnalysis.WeakClosure81

end

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W] {X : Subgroup (MulAut W)}

omit [Finite W] in
public theorem w16g_finsum_eq_four {X : Subgroup (MulAut W)}
    (u₁ u₂ c d : s13IsoComps X)
    (h12 : u₁ ≠ u₂) (h1c : u₁ ≠ c) (h1d : u₁ ≠ d)
    (h2c : u₂ ≠ c) (h2d : u₂ ≠ d) (hcd : c ≠ d)
    (f : ↥(s13IsoComps X) → ZMod 3)
    (hf : ∀ U, U ≠ u₁ → U ≠ u₂ → U ≠ c → U ≠ d → f U = 0) :
    ∑ᶠ U, f U = f u₁ + f u₂ + f c + f d := by
  classical
  have hsupp : Function.support f ⊆
      (↑({u₁, u₂, c, d} : Finset ↥(s13IsoComps X)) : Set ↥(s13IsoComps X)) := by
    intro U hU
    simp only [Function.mem_support] at hU
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hU (hf U hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2)
  rw [finsum_eq_finsetSum_of_support_subset f hsupp]
  have h1 : u₁ ∉ ({u₂, c, d} : Finset ↥(s13IsoComps X)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h1c, h1d⟩
  have h2 : u₂ ∉ ({c, d} : Finset ↥(s13IsoComps X)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h2c, h2d⟩
  have h3 : c ∉ ({d} : Finset ↥(s13IsoComps X)) := by
    simpa using hcd
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  ring

end CFSG.LocalAnalysis.WeakClosure81
