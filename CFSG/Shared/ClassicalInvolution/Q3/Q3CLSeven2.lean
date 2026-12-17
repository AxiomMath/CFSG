module

public import CFSG.ClassicalInvolution.Q3.Q3CLSeven2
import CFSG.ClassicalInvolution.Asc77.AscT8V2

namespace CFSG.ClassicalInvolution.Q3.Q3T8.Asc77.T8V
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77.Thompson
open CFSG.ClassicalInvolution.Asc77.T8V
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)} {W : Subgroup G}

public theorem exists_sq_root (c : Q3CL.Thompson.Ctx Ω W) (ρ : Rep Ω W) {z : G} (hz : IsUniqueInvolution
    ρ.K z) :
    ∃ g : G, g ∈ ρ.K ⊓ W ∧ g ∈ ρ.R ∧ g * g = z := by
  obtain ⟨h1, -, hcyc, h4, -⟩ := Q3CL.Thompson.inf_W_of_mem_D c.hΩ c.hW ρ.hR ρ.hK ρ.hRK
  have hzKW : z ∈ ρ.K ⊓ W :=
    Q3CL.Thompson.uniqueInvolution_mem_W c.hΩ c.hW ρ.hK ρ.hR ρ.hRK hz
  have hzU : z ∈ ρ.R ⊓ W := h1 ▸ hzKW
  have hU2 : IsPGroup 2 ↥(ρ.R ⊓ W) := (isPGroup_of_mem_WSet c.hW).to_inf_right
  obtain ⟨g, hg, hgg⟩ := exists_mul_self_eq_of_cyclic (ρ.R ⊓ W) hU2 h4 hzU hz.sq hz.ne_one
  exact ⟨g, h1 ▸ hg, hg.1, hgg⟩

end CFSG.ClassicalInvolution.Q3.Q3T8.Asc77.T8V
