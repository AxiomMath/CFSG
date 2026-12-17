module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Finite.Defs
import CFSG.ClassicalInvolution.Asc77.AscT8T12Eng

namespace CFSG.ClassicalInvolution.Asc77.T8T
open CFSG.ClassicalInvolution
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

omit [IsSimpleGroup G] in
public theorem closure_pair_eq_of_mul {z t₁ t₂ : G} (hz : z * z = 1) (h : t₂ = z * t₁) :
    Subgroup.closure ({t₂, z} : Set G) = Subgroup.closure ({t₁, z} : Set G) := by
  exact closure_pair_eq_of_mulE hz h

end CFSG.ClassicalInvolution.Asc77.T8T
